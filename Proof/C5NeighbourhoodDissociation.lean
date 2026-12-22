module
import all C5SevenRimGraphCandidate

/-! Christian Hissibini, private. A pentagon-free neighbourhood has
no simple three-edge path. Removing one centre for every cluster of
at least three vertices leaves an induced matching and isolates. -/
namespace Erdos556External.C5NeighbourhoodDissociation

open RamseyC9 C5ArrangeMatching
set_option autoImplicit false

def NoThree {n : Nat} (H : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ a∈S,∀ b∈S,∀ c∈S,∀ d∈S, a≠c → a≠d → b≠d →
    H.Adj a b → H.Adj b c → H.Adj c d → False

private theorem open_ne {n : Nat} {H : Graph n} {a b : Fin n} (edge : H.Adj a b) : a≠b :=
  fun e=>H.loopless b (e ▸ edge)

theorem select {n : Nat} (H : Graph n) (S : Finset (Fin n)) (none : NoThree H S) :
    ∃ U : Finset (Fin n), U⊆S ∧ UniqueNeighbour H U ∧ 2*S.card≤3*U.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases quiet : UniqueNeighbour H S
    · exact ⟨S,Finset.Subset.rfl,quiet,by omega⟩
    simp only [UniqueNeighbour,not_forall,not_imp] at quiet
    obtain ⟨centre,belongs,b,hb,c,hc,edgeB,edgeC,apart⟩ := quiet
    let A := S.filter (H.Adj centre)
    let T := insert centre A
    let rest := S \ T
    have inS : A⊆S := Finset.filter_subset _ _
    have notA : centre∉A := fun h=>H.loopless centre (Finset.mem_filter.mp h).2
    have bA : b∈A := Finset.mem_filter.mpr ⟨hb,edgeB⟩
    have cA : c∈A := Finset.mem_filter.mpr ⟨hc,edgeC⟩
    have two : 2≤A.card := Finset.one_lt_card.mpr ⟨b,bA,c,cA,apart⟩
    have tWithin : T⊆S := Finset.insert_subset_iff.mpr ⟨belongs,inS⟩
    have restWithin : rest⊆S := Finset.sdiff_subset
    have centreT : centre∈T := Finset.mem_insert_self _ _
    have smaller : rest ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨restWithin,?_⟩
      intro same
      exact (Finset.mem_sdiff.mp (same.symm ▸ belongs)).2 centreT
    have cut (x : Fin n) (hx : x∈A) (w : Fin n) (hw : w∈rest) : ¬H.Adj x w := by
      intro link
      have wx : w∉T := (Finset.mem_sdiff.mp hw).2
      have wCentre : w≠centre := fun eq=>wx (eq.symm ▸ centreT)
      have differs (a : Fin n) (ha : a∈A) : w≠a := by
        intro eq
        exact wx (Finset.mem_insert_of_mem (eq.symm ▸ ha))
      have centreX := (Finset.mem_filter.mp hx).2
      by_cases self : x=b
      · have xc : x≠c := fun eq=>apart (self.symm.trans eq)
        exact none w (restWithin hw) x (inS hx) centre belongs c hc wCentre (differs c cA)
          xc (H.symmetric link) (H.symmetric centreX) edgeC
      exact none w (restWithin hw) x (inS hx) centre belongs b hb wCentre (differs b bA)
        self (H.symmetric link) (H.symmetric centreX) edgeB
    have allowedA : UniqueNeighbour H A := by
      intro x hx y hy z hz xy xz
      by_contra! different
      have toCentre := H.symmetric (Finset.mem_filter.mp hz).2
      exact none y (inS hy) x (inS hx) z (inS hz) centre belongs different
        (open_ne (H.symmetric (Finset.mem_filter.mp hy).2)) (open_ne (H.symmetric (Finset.mem_filter.mp hx).2))
        (H.symmetric xy) xz toCentre
    have inherited : NoThree H rest := by
      intro x hx y hy z hz w hw
      exact none x (restWithin hx) y (restWithin hy) z (restWithin hz) w (restWithin hw)
    obtain ⟨U,uWithin,uMatches,uCap⟩ := ih rest smaller inherited
    refine ⟨A∪U,Finset.union_subset inS (uWithin.trans restWithin),?_,?_⟩
    · intro x hx y hy z hz xy xz
      rcases Finset.mem_union.mp hx with xA | xU
      · rcases Finset.mem_union.mp hy with yA | yU
        · rcases Finset.mem_union.mp hz with zA | zU
          · exact allowedA x xA y yA z zA xy xz
          exact (cut x xA z (uWithin zU) xz).elim
        exact (cut x xA y (uWithin yU) xy).elim
      rcases Finset.mem_union.mp hy with yA | yU
      · exact (cut y yA x (uWithin xU) (H.symmetric xy)).elim
      rcases Finset.mem_union.mp hz with zA | zU
      · exact (cut z zA x (uWithin xU) (H.symmetric xz)).elim
      exact uMatches x xU y yU z zU xy xz
    have disjoint : Disjoint A U := Finset.disjoint_left.mpr (by
      intro x ha hu
      exact (Finset.mem_sdiff.mp (uWithin hu)).2 (Finset.mem_insert_of_mem ha))
    have split := Finset.card_sdiff_add_card_eq_card tWithin
    change rest.card+T.card=S.card at split
    have add : T.card=A.card+1 := Finset.card_insert_of_notMem notA
    rw [Finset.card_union_of_disjoint disjoint]
    omega

set_option pp.fullNames true in
#check @select
#print axioms select

end Erdos556External.C5NeighbourhoodDissociation
