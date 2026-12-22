module
public meta import Lean.PrivateName

import all TeamC52ContactPattern
import all TeamC52Swap
import all TeamC52Insert
import all TeamC52Hamiltonian

/-! Private Erdős #556 collaboration under Christian Hissibini.
Transport the physical 51-rim and its degrees to the cyclic contact-count module. -/
namespace Erdos556External.TeamC52Contacts

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
open TeamC52PairCount
open Finset
open scoped BigOperators
set_option autoImplicit false

def index (j : I) : Fin 51 := ⟨j.val,ZMod.val_lt j⟩

def label (j : Fin 51) : I := (j.val:I)

theorem index_label (j : Fin 51) : index (label j)=j := by
  apply Fin.ext
  change (↑j.val:I).val=j.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem label_index (j : I) : label (index j)=j := ZMod.natCast_zmod_val j

def coords : I ≃ Fin 51 := ⟨index,label,label_index,index_label⟩

theorem index_step (j : I) (k : Nat) : cycleStep (index j) k=index (j+k) := by
  apply Fin.ext
  change (j.val+k)%51=(j+(k:I)).val
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]

noncomputable def contacts (G : Graph 53) (R : Rim G 51) (a : Fin 53) : Finset I := by
  classical
  exact univ.filter fun i=>(relation G).Adj a (R.vertices (index i))

theorem touches {G : Graph 53} {R : Rim G 51} {a : Fin 53} {i : I} :
    i ∈ contacts G R a ↔ (relation G).Adj a (R.vertices (index i)) := by
  classical
  simp [contacts]

macro "teamC64OutsideFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

theorem corresponding (G : Graph 53) (R : Rim G 51) (a : Fin 53) :
    contacts G R a =
      ((teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.touches) G R a).map
        coords.symm.toEmbedding := by
  classical
  ext j
  rw [touches,mem_map]
  constructor
  · intro h
    refine ⟨index j,?_,label_index j⟩
    exact (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr h
  rintro ⟨i,h,e⟩
  change label i=j at e
  rw [←e,index_label]
  exact (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mp h

theorem separated (G : Graph 53) (R : Rim G 51) (a : Fin 53)
    (off : a∉Set.range R.vertices) (avoid : ¬G.ContainsCycle 52) :
    Disjoint (contacts G R a) (shift (contacts G R a) 1) := by
  rw [disjoint_left]
  intro i atI prev
  have h := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G R (by decide) a off avoid
  let j := i-1
  have atJ : j∈contacts G R a := shifted.mp prev
  have p : cycleStep (index j) 1=index i := by
    rw [index_step]
    change index ((i-1)+1)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atI)
  exact h _ jContact (p.symm ▸ iContact)

theorem cross (G : Graph 53) (R : Rim G 51) (a b : Fin 53)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬G.ContainsCycle 52) :
    Disjoint (shift (contacts G R a) 2) (contacts G R b) := by
  rw [disjoint_left]
  intro i fromA fromB
  have h := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.noTwo)
    G R (by decide) a b diff ao bo ab avoid
  let j := i-2
  have atJ : j∈contacts G R a := shifted.mp fromA
  have p : cycleStep (index j) 2=index i := by
    rw [index_step]
    change index ((i-2)+2)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp fromB)
  exact h _ jContact (p.symm ▸ iContact)

noncomputable def deg (G : Graph 53) (x : Fin 53) : Nat :=
  (relation G).degreeIn (List.finRange 53) x

noncomputable def rimDeg (G : Graph 53) (R : Rim G 51) (i : I) : Nat :=
  deg G (R.vertices (index i))

theorem weight_eq (G : Graph 53) (R : Rim G 51) (a b : Fin 53)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) :
    TeamC52Swap.pairWeight G a b=(contacts G R a).card+(contacts G R b).card+2 := by
  classical
  let H := relation G
  have all := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have payment (x : Fin 53) (p : H.degreeIn [a,b] x=1) :
    deg G x=(contacts G R x).card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj x z))
    change deg G x=H.degreeIn ([a,b]++(List.finRange 51).map R.vertices) x at list
    rw [list,H.degreeIn_append,p]
    change 1+(relation G).degreeIn ((List.finRange 51).map R.vertices) x=_
    rw [(teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.degree) G R x,
      corresponding,card_map,Nat.add_comm]
  have pa := payment a (by simp [RamseyC9.Graph.degreeIn, H.loopless a, show H.Adj a b from ab])
  have pb := payment b (by simp [RamseyC9.Graph.degreeIn, H.loopless b,
    show H.Adj b a from H.symmetric ab])
  change deg G a+deg G b=_
  omega

theorem edge_sum (G : Graph 53) (R : Rim G 51) (a b : Fin 53)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices) :
    2*G.edgeCount = (∑ i, rimDeg G R i) + TeamC52Swap.pairWeight G a b := by
  classical
  let H := relation G
  have all := (teamC64OutsideFact% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have sum := (all.map (deg G)).sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at sum
  have handshake := H.degree_sum (List.finRange 53)
  rw [H.edgeCountIn_finRange] at handshake
  change ((List.finRange 53).map (deg G)).sum=2*H.edgeCount at handshake
  rw [show H.edgeCount=G.edgeCount from edge_count G] at handshake
  have fin : ((List.finRange 51).map (deg G ∘ R.vertices)).sum =
      ∑ i : Fin 51, (deg G ∘ R.vertices) i := by
    rw [sum_list_map_count]
    have cover : (List.finRange 51).toFinset=univ := by ext i;simp
    have one (i : Fin 51) : List.count i (List.finRange 51)=1 :=
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
    simp [cover,one]
  have zz := coords.sum_comp (deg G ∘ R.vertices)
  change (∑ i, rimDeg G R i)=_ at zz
  rw [handshake,fin,←zz] at sum
  change 2*G.edgeCount=deg G a+deg G b+0+(∑ i, rimDeg G R i) at sum
  change 2*G.edgeCount=(_ : Nat)+ (deg G a+deg G b)
  omega

theorem cheap (G : Graph 53) (P : C13HamiltonianPredecessors.Two G)
    (maximal : TeamC52Swap.Maximal G P) (i : I)
    (exchange : i∈exchangeable (contacts G P.retained P.first) (contacts G P.retained P.second)) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤
      TeamC52Swap.pairWeight G P.first P.second := by
  have eq1 : cycleStep (index i) 1=index (i+1) := index_step i 1
  have eq2 : cycleStep (index i) 2=index (i+2) := index_step i 2
  have eq3 : cycleStep (index i) 3=index (i+3) := index_step i 3
  have contact3 (x : Fin 53) : i∈shift (contacts G P.retained x) (-3) →
      (relation G).Adj x (P.retained.vertices (cycleStep (index i) 3)) := by
    intro h
    rw [eq3]
    apply touches.mp
    simpa only [sub_neg_eq_add] using shifted.mp h
  have go (x y : Fin 53) (d : x≠y) (xo : x∉Set.range P.retained.vertices)
      (yo : y∉Set.range P.retained.vertices) (xy : (relation G).Adj x y)
      (onx : i∈contacts G P.retained x) (ony : i∈shift (contacts G P.retained y) (-3)) :=
    TeamC52Swap.maximal_swap G P maximal (index i) x y d xo yo xy
      ((relation G).symmetric (touches.mp onx)) (contact3 y ony)
  rw [exchangeable,mem_union,mem_inter,mem_inter] at exchange
  rcases exchange with h|h
  · have o := go P.first P.second P.different P.freshFirst P.freshSecond P.edge h.1 h.2
    rw [eq1,eq2] at o
    exact o
  have o := go P.second P.first P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) h.1 h.2
  rw [eq1,eq2] at o
  exact o

#print axioms edge_sum
#print axioms weight_eq
#print axioms cheap

end Erdos556External.TeamC52Contacts
