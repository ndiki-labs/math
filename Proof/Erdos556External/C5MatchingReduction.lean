module
import all Erdos556External.C5NineMatchingCertificate
import all Erdos556External.ExactColourSaturation
import Mathlib.Data.Fintype.EquivFin

/-! Christian Hissibini, private. Transport the nine-vertex bound to
actual colourings. This excludes a bipartite dominant colour at order 17. -/
namespace Erdos556External.C5MatchingReduction

open Erdos556 C5NineMatchingCertificate
open RamseyC9 (colourGraph)
set_option autoImplicit false

private def relabel (c d : Fin 3) : Fin 3 :=
  if d=c then 2 else if d=2 then c else d

private theorem relabel_injective (c : Fin 3) : Function.Injective (relabel c) := by
  have finite : ∀ c a b : Fin 3, relabel c a=relabel c b → a=b := by decide
  exact fun a b eq => finite c a b eq

private theorem relabel_selected (c d : Fin 3) :
    relabel c d=2 ↔ d=c := by
  have finite : ∀ c d : Fin 3, relabel c d=2 ↔ d=c := by decide
  exact finite c d

theorem matching_view_hits_colour {N : Nat} (bound : TwoColourBound)
    (colour : EdgeColouring N) (symmetric : ∀ a b, colour a b=colour b a)
    (cycleFree : ¬MonochromaticCycle 5 colour) (c : Fin 3)
    (f : Fin 9 → Fin N) (embed : Function.Injective f) :
    ∃ a b, Allowed a b ∧ colour (f a) (f b)=c := by
  by_contra absent
  let view : EdgeColouring 9 := fun a b => relabel c (colour (f a) (f b))
  have symmetricView (a b : Fin 9) : view a b=view b a := by
    unfold view
    rw [symmetric (f a) (f b)]
  have withoutSelected (a b : Fin 9) (allowed : Allowed a b) : view a b≠2 := by
    intro selected
    exact absent ⟨a,b,allowed,(relabel_selected _ _).mp selected⟩
  obtain ⟨w,d,same⟩ := bound view symmetricView withoutSelected
  let vertex (i : Fin 5) := f (w.val i)
  refine cycleFree ⟨vertex,embed.comp w.property.1,
    colour (vertex 0) (vertex (next 0)),?_⟩
  intro i
  apply relabel_injective c
  exact (same i).trans (same 0).symm

theorem chosen_colour_not_bipartite (bound : TwoColourBound)
    (colour : EdgeColouring 17) (symmetric : ∀ a b, colour a b=colour b a)
    (cycleFree : ¬MonochromaticCycle 5 colour) (c : Fin 3) :
    ¬∃ part : Fin 17 → Bool, ∀ a b, (colourGraph colour symmetric c).Adj a b →
      part a≠part b := by
  rintro ⟨part,proper⟩
  let school (d : Bool) := (Finset.univ : Finset (Fin 17)).filter fun v => part v=d
  have complement : (Finset.univ : Finset (Fin 17)).filter (fun v => ¬part v=true) =
      school false := by
    ext v
    cases vPart : part v <;> simp [school,vPart]
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 17))) (fun v => part v=true)
  rw [complement] at partition
  change (school true).card+(school false).card=(Finset.univ : Finset (Fin 17)).card at partition
  simp only [Finset.card_univ,Fintype.card_fin] at partition
  obtain ⟨d,many⟩ : ∃ d, 9≤(school d).card := by
    by_cases eight : 9≤(school true).card
    · exact ⟨true,eight⟩
    exact ⟨false,by omega⟩
  let S := school d
  have size : 9≤Fintype.card S := by simpa [S] using many
  let label (i : Fin 9) : Fin (Fintype.card S) := ⟨i.val,i.isLt.trans_le size⟩
  let pick (i : Fin 9) : S := (Fintype.equivFin S).symm (label i)
  let f (i : Fin 9) : Fin 17 := (pick i).val
  have oneToOne : Function.Injective f := by
    intro a b eq
    have samePick : pick a=pick b := Subtype.ext eq
    have sameIndex : label a=label b := (Fintype.equivFin S).symm.injective samePick
    exact Fin.ext (congrArg (fun i : Fin (Fintype.card S) => i.val) sameIndex)
  obtain ⟨a,b,allowed,edge⟩ := matching_view_hits_colour bound colour symmetric cycleFree c f oneToOne
  have ends : ∀ i, part (f i)=d := by
    intro i
    have inSchool : f i∈school d := (pick i).property
    exact (Finset.mem_filter.mp inSchool).2
  have distinct : f a≠f b := fun eq =>
    allowed (congrArg (fun i : Fin 9 => i.val/2) (oneToOne eq))
  exact proper (f a) (f b) ⟨distinct,edge⟩ ((ends a).trans (ends b).symm)

theorem recruit_nonbipartite {colour : EdgeColouring 17} (bound : TwoColourBound)
    (sym : ∀ a b, colour a b=colour b a) (cycleFree : ¬MonochromaticCycle 5 colour) :
    ∃ filled : EdgeColouring 17, ∃ symmetric : ∀ a b, filled a b=filled b a,
      ∃ c : Fin 3, ¬MonochromaticCycle 5 filled ∧
        46≤(colourGraph filled symmetric c).edgeCount ∧
        (∀ a b, a≠b → ¬(colourGraph filled symmetric c).Adj a b →
          Nonempty ((colourGraph filled symmetric c).SimplePath 4 a b)) ∧
        ¬∃ part : Fin 17 → Bool, ∀ a b, (colourGraph filled symmetric c).Adj a b →
          part a≠part b := by
  obtain ⟨filled,symmetric,c,absence,count,atMissing⟩ :=
    ExactColourSaturation.recruit_c5 colour sym cycleFree
  exact ⟨filled,symmetric,c,absence,count,atMissing,
    chosen_colour_not_bipartite bound filled symmetric absence c⟩

#print axioms matching_view_hits_colour
#print axioms chosen_colour_not_bipartite
#print axioms recruit_nonbipartite

end Erdos556External.C5MatchingReduction
