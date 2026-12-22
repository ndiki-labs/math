module
import all Erdos556External.CliqueForestAugment
import all Erdos556.CommonNeighbourPools

/-! Private #556, Christian Hissibini. Necessary bounded recruitment
for C11-STABLES (used domain m>=6) and C13-NOYAU-9-12. The maximum
is over a bounded edge/witness count, not an enumeration of graphs.
Both the zero forest and every augmentation are actual graph objects.
The source three-colour kernel exclusions remain OPEN until consumed.
-/
namespace Erdos556External.CliqueForestMaximal
open Erdos556 Erdos556Splices CliqueWitnessForest
set_option autoImplicit false

def heads {N : Nat} (chunks : List (List (Fin N))) : List (Fin N) :=
  chunks.filterMap (fun p => p.head?)

private theorem bounded_maximum (P : Nat → Prop) (atZero : P 0) (bound : Nat) :
    ∃ j,j≤bound ∧ P j ∧ ∀ i,i≤bound → P i → i≤j := by
  classical
  induction bound with
  | zero => exact ⟨0,by omega,atZero,by intro i hi _;omega⟩
  | succ bound ih =>
    by_cases atTop : P (bound+1)
    · exact ⟨bound+1,by omega,atTop,by intro i hi _;omega⟩
    · obtain ⟨j,small,possible,maximal⟩ := ih
      refine ⟨j,by omega,possible,?_⟩
      intro i hi given
      by_cases earlier : i≤bound
      · exact maximal i earlier given
      · have same : i=bound+1 := by omega
        exact False.elim (atTop (same ▸ given))

theorem recruit {N gap : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (C eligible : List (Fin N)) (distinct : C.Nodup)
    (clique : ∀ x∈C,∀ y∈C,x≠y → colour x y=c)
    (_positive : 0<gap) (three : 3≤C.length+gap)
    (cycleFree : ¬MonochromaticCycle (C.length+gap) colour) :
    ∃ j,∃ F : Forest colour c C eligible j,j+1≤gap ∧
      ∀ v∈eligible,v∉C → v∉F.witnesses →
        ∀ x∈heads F.components,∀ y∈heads F.components,
          colour v x=c → colour v y=c → x=y := by
  classical
  let P := fun j => Nonempty (Forest colour c C eligible j)
  have atZero : P 0 := CliqueWitnessForest.zero colour c C eligible distinct
  obtain ⟨j,bound,possible,maximal⟩ := bounded_maximum P atZero gap
  obtain ⟨F⟩ := possible
  have below : j+1≤gap := by
    by_contra absent
    have same : j=gap := by omega
    exact cycleFree (by simpa only [same] using CliqueWitnessForest.cycle colour c C eligible clique F (by omega))
  refine ⟨j,F,below,?_⟩
  intro v vIn outside fresh x hx y hy first last
  by_contra different
  obtain ⟨p,pIn,pHead⟩ := List.mem_filterMap.mp hx
  obtain ⟨q,qIn,qHead⟩ := List.mem_filterMap.mp hy
  have next : P (j+1) := CliqueForestAugment.augment colour symmetric c C eligible F p q pIn qIn
    x y v pHead qHead different vIn outside fresh first last
  have contradiction := maximal (j+1) below next
  omega

theorem heads_sublist {N : Nat} (chunks : List (List (Fin N))) :
    (heads chunks).Sublist chunks.flatten := by
  induction chunks with
  | nil => exact .slnil
  | cons p ps ih =>
    cases p with
    | nil => simpa only [heads,List.filterMap_cons,List.head?_nil,List.flatten_cons,List.nil_append] using ih
    | cons x xs =>
      have tail : (heads ps).Sublist (xs++ps.flatten) := by
        simpa using (List.nil_sublist xs).append ih
      simpa only [heads,List.filterMap_cons,List.head?_cons,List.flatten_cons,List.cons_append] using tail.cons_cons x

theorem heads_length {N : Nat} (chunks : List (List (Fin N)))
    (nonempty : ∀ p∈chunks,p≠[]) : (heads chunks).length=chunks.length := by
  induction chunks with
  | nil => rfl
  | cons p ps ih =>
    have tailNE : ∀ q∈ps,q≠[] := fun q hq => nonempty q (List.mem_cons_of_mem p hq)
    have tail := ih tailNE
    cases p with
    | nil => exact False.elim (nonempty [] (by simp) rfl)
    | cons x xs =>
      simpa only [heads,List.filterMap_cons,List.head?_cons,List.length_cons] using congrArg Nat.succ tail

theorem actual_representatives {N j : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (C eligible : List (Fin N)) (F : Forest colour c C eligible j) :
    (heads F.components).Nodup ∧ heads F.components⊆C ∧ (heads F.components).length+j=C.length := by
  have flatND := F.vertices.nodup_iff.mpr F.distinct
  refine ⟨flatND.sublist (heads_sublist F.components),?_,?_⟩
  · intro x hx
    obtain ⟨p,pIn,pHead⟩ := List.mem_filterMap.mp hx
    exact F.endpoints p pIn x (Or.inl pHead)
  · rw [heads_length F.components F.nonempty]
    exact F.componentOrder

theorem neighbour_cap {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A : List (Fin N)) (distinct : A.Nodup) (v : Fin N)
    (unique : ∀ x∈A,∀ y∈A,colour v x=c → colour v y=c → x=y) :
    (CommonNeighbourPools.neighbours A colour c v).length≤1 := by
  classical
  let choices := CommonNeighbourPools.neighbours A colour c v
  have nd : choices.Nodup := distinct.filter _
  have info : ∀ x∈choices,x∈A ∧ colour v x=c := by
    intro x hx
    simpa [choices,CommonNeighbourPools.neighbours] using hx
  change choices.length≤1
  by_contra tooMany
  have two : 2≤choices.length := by omega
  let x := choices[0]'(by omega)
  let y := choices[1]'(by omega)
  have hx := info x (List.getElem_mem _)
  have hy := info y (List.getElem_mem _)
  have same : x=y := unique x hx.1 y hy.1 hx.2 hy.2
  have impossible := nd.eq_of_getElem_eq (by omega : 0<choices.length) (by omega : 1<choices.length) same
  omega

theorem recruit_representatives {N gap : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (C eligible : List (Fin N)) (distinct : C.Nodup)
    (clique : ∀ x∈C,∀ y∈C,x≠y → colour x y=c)
    (positive : 0<gap) (three : 3≤C.length+gap)
    (cycleFree : ¬MonochromaticCycle (C.length+gap) colour) :
    ∃ j,∃ F : Forest colour c C eligible j,∃ A : List (Fin N),
      j+1≤gap ∧ A.Nodup ∧ A⊆C ∧ A.length+j=C.length ∧
      ∀ v∈eligible,v∉C → v∉F.witnesses →
        (CommonNeighbourPools.neighbours A colour c v).length≤1 := by
  obtain ⟨j,F,small,unique⟩ := recruit colour symmetric c C eligible distinct clique positive three cycleFree
  obtain ⟨nd,inside,size⟩ := actual_representatives colour c C eligible F
  refine ⟨j,F,heads F.components,small,nd,inside,size,?_⟩
  intro v hv outside fresh
  exact neighbour_cap colour c (heads F.components) nd v (unique v hv outside fresh)

#print axioms Erdos556External.CliqueForestMaximal.recruit
#print axioms Erdos556External.CliqueForestMaximal.actual_representatives
#print axioms Erdos556External.CliqueForestMaximal.recruit_representatives
end Erdos556External.CliqueForestMaximal
