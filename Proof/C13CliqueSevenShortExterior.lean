module
import all C13CliqueSevenCircumference
import all C13CliqueCycleRoutes
import all C13CliqueSevenHighAnchors

/-! Christian Hissibini, private. If the exterior has few unmarked
vertices, its seven- and eight-cycles also supply a forbidden return. -/
namespace Erdos556External.C13CliqueSevenShortExterior

open RamseyC12 C12RostaFrame C12CliqueExteriorPaths C13CliqueRestrictedEar
open C12ShortCircumference (relation edge_count)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

def cap (r s : Nat) : Nat :=
  if s≤4 then 3*(r-1) else if s=5 then 7*(r-1)/2 else 4*(r-1)

private def three_separated (k : Nat) : Prop :=
  ∀ a b c : Fin k,a≠b → a≠c → b≠c →
    ∃ l : Fin k,5≤l.val ∧ ∃ u v : Fin k,
      (u=a ∨ u=b ∨ u=c) ∧ (v=a ∨ v=b ∨ v=c) ∧ cycleStep u l.val=v

private theorem sep7 : three_separated 7 := by unfold three_separated;decide +kernel
private theorem sep8 : three_separated 8 := by unfold three_separated;decide +kernel

private theorem arc_return {n k : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n) (R : Rim G k)
    (exterior : ∀ i,R.vertices i∉Set.range f)
    (checked : three_separated k) (a b c : Fin k) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (marked : ∀ i,i=a ∨ i=b ∨ i=c → 2≤(attachments G f (R.vertices i)).card) :
    ∃ l,5≤l ∧ Nonempty (Route G f l) := by
  obtain ⟨l,long,u,v,hu,hv,step⟩ := checked a b c ab ac bc
  obtain ⟨path⟩ := C13PathsOnDisjointSets.rim G R l.isLt (Or.inl step)
  have live : 0<(attachments G f (R.vertices v)).card := by have := marked v hv;omega
  obtain ⟨x,y,ne,left,right⟩ := distinct_labels (marked u hu) live
  refine ⟨l.val,long,⟨⟨R.vertices u,R.vertices v,x,y,ne,left,right,path.path,?_⟩⟩⟩
  intro i seen
  obtain ⟨j,meet⟩ := path.contained i
  exact exterior j (meet.symm ▸ seen)

theorem paid {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n) (S : Finset (Fin n))
    (clean : ∀ x∈S,x∉Set.range f) (two : (relation G).IsTwoConnected)
    (noLong : ¬∃ k,5≤k ∧ Nonempty (Route G f k)) :
    G.edgeCountIn S.toList≤cap S.card (S.filter (fun x=>(attachments G f x).card < 2)).card := by
  classical
  let s := (S.filter (fun x=>(attachments G f x).card < 2)).card
  let g (i : Fin S.card) : Fin n := (S.equivFin.symm i).val
  have once : Function.Injective g := fun _ _ eq=>S.equivFin.symm.injective (Subtype.ext eq)
  have inS (i : Fin S.card) : g i∈S := (S.equivFin.symm i).property
  have order : ((List.finRange S.card).map g).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map once) S.nodup_toList).mpr
    intro x
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    exact ⟨fun ⟨i,eq⟩=>eq ▸ inS i,fun h=>⟨S.equivFin ⟨x,h⟩,by simp [g]⟩⟩
  have eq := G.edgeCountIn_induced g once (List.finRange S.card)
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm order] at eq
  rw [←eq,←edge_count]
  let H := relation (G.induced g once)
  change H.edgeCount≤cap S.card s
  have exclude {k : Nat} (large : 7≤k) (few : s+3≤k)
      (R : Rim G k) (inS : ∀ i,R.vertices i∈S) : False := by
    have exterior (i : Fin k) := clean _ (inS i)
    by_cases high : 9≤k
    · exact noLong (C13CliqueCycleRoutes.route G f (by decide) two R (by omega) (by omega)
        (Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩ h;exact exterior i h)))
    have checks : three_separated k := by
      rcases (show k=7 ∨ k=8 by omega) with rfl|rfl
      · exact sep7
      exact sep8
    let light := (Finset.univ : Finset (Fin k)).filter
      (fun i=>(attachments G f (R.vertices i)).card < 2)
    let heavy := (Finset.univ : Finset (Fin k)).filter
      (fun i=>2≤(attachments G f (R.vertices i)).card)
    have portion : light.map R.vertices⊆S.filter (fun x=>(attachments G f x).card < 2) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_filter.mpr ⟨inS i,(Finset.mem_filter.mp hi).2⟩
    have fit := Finset.card_le_card portion
    rw [Finset.card_map] at fit
    change light.card≤s at fit
    have apart : Disjoint light heavy := Finset.disjoint_left.mpr (by
      intro i l h
      have := (Finset.mem_filter.mp l).2
      have := (Finset.mem_filter.mp h).2
      omega)
    have covers : light∪heavy=Finset.univ := by
      ext i
      simp only [light,heavy,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      omega
    have size := Finset.card_union_of_disjoint apart
    rw [covers,Finset.card_univ,Fintype.card_fin] at size
    obtain ⟨T,sub,eq⟩ := Finset.exists_subset_card_eq (show 3≤heavy.card by omega)
    let e := (finCongr eq.symm).trans T.equivFin.symm
    let v : Fin 3 ↪ Fin k := ⟨fun i=>(e i).val,fun _ _ h=>e.injective (Subtype.ext h)⟩
    have mark (i : Fin 3) : 2≤(attachments G f (R.vertices (v i))).card :=
      (Finset.mem_filter.mp (sub (e i).property)).2
    have labels (i : Fin k) (which : i=v 0 ∨ i=v 1 ∨ i=v 2) :
        2≤(attachments G f (R.vertices i)).card := by
      rcases which with rfl|rfl|rfl
      · exact mark 0
      · exact mark 1
      exact mark 2
    exact noLong (arc_return G f R exterior checks (v 0) (v 1) (v 2)
      (fun h=>(by decide : (0:Fin 3)≠1) (v.injective h))
      (fun h=>(by decide : (0:Fin 3)≠2) (v.injective h))
      (fun h=>(by decide : (1:Fin 3)≠2) (v.injective h)) labels)
  have lifting (k : Nat) (large : 7≤k) (help : ∀ l,k≤l → l < 9 → s+3≤l) :
      ¬H.HasCycleAtLeast k := by
    rintro ⟨l,big,w,one,links⟩
    let R : Rim G l := ⟨⟨g∘w,once.comp one⟩,fun i j replacement=>by
      have next : cycleStep i 1=j := Fin.ext replacement.symm
      have e := links i
      rw [next] at e
      exact e⟩
    have actual (i : Fin l) : R.vertices i∈S := inS (w i)
    by_cases tall : 9≤l
    · exact noLong (C13CliqueCycleRoutes.route G f (by decide) two R (by omega) (by omega)
        (Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩ h;exact clean _ (actual i) h)))
    exact exclude (by omega) (help l big (by omega)) R actual
  unfold cap
  split
  · have no := lifting 7 (by decide) (by intro l lo hi;omega)
    exact C13CliqueEightShortBudget.cap_of_short_cycles H no
  split
  · have no := lifting 8 (by decide) (by intro l lo hi;omega)
    have estimate := C13CliqueSevenCircumference.at_eight H no
    omega
  have no := lifting 9 (by decide) (by intro l lo hi;omega)
  have estimate := C13CliqueSevenCircumference.at_nine H no
  omega

#print axioms paid
end Erdos556External.C13CliqueSevenShortExterior
