module
public meta import Lean.PrivateName
import all NearQuarterLowPair
import all C13HamiltonianOutsidePair

/-! Private Erdős #556 collaboration under Christian Hissibini.
Transport the physical rim and its degrees to the generalized cyclic
contact-count module. Reuse of the team's exact C72 transport. -/
namespace Erdos556External.NearQuarterRimContacts

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
open NearQuarterLowPair
open Finset
open scoped BigOperators
set_option autoImplicit false
variable {rim : Nat} [NeZero rim]

def index (j : ZMod rim) : Fin rim := ⟨j.val,ZMod.val_lt j⟩

def label (j : Fin rim) : ZMod rim := j.val

theorem index_label (j : Fin rim) : index (label j)=j := by
  apply Fin.ext
  change (↑j.val : ZMod rim).val=j.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem label_index (j : (ZMod rim)) : label (index j)=j := ZMod.natCast_zmod_val j

def coords : (ZMod rim) ≃ Fin rim := ⟨index,label,label_index,index_label⟩

theorem index_step (j : (ZMod rim)) (k : Nat) : cycleStep (index j) k=index (j+(k : ZMod rim)) := by
  apply Fin.ext
  change (j.val+k)%rim=(j+(k:(ZMod rim))).val
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]

noncomputable def contacts (G : Graph (rim+2)) (R : Rim G rim) (a : Fin (rim+2)) : Finset (ZMod rim) := by
  classical
  exact univ.filter fun i=>(relation G).Adj a (R.vertices (index i))

theorem touches {G : Graph (rim+2)} {R : Rim G rim} {a : Fin (rim+2)} {i : (ZMod rim)} :
    i ∈ contacts G R a ↔ (relation G).Adj a (R.vertices (index i)) := by
  classical
  simp [contacts]

macro "nearQuarterOutsideFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

theorem corresponding (G : Graph (rim+2)) (R : Rim G rim) (a : Fin (rim+2)) :
    contacts G R a =
      ((nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.touches) G R a).map
        coords.symm.toEmbedding := by
  classical
  ext j
  rw [touches,mem_map]
  constructor
  · intro h
    refine ⟨index j,?_,label_index j⟩
    exact (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr h
  rintro ⟨i,h,e⟩
  change label i=j at e
  rw [←e,index_label]
  exact (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mp h

theorem separated (large : 3 ≤ rim) (G : Graph (rim+2)) (R : Rim G rim) (a : Fin (rim+2))
    (off : a∉Set.range R.vertices) (avoid : ¬G.ContainsCycle (rim+1)) :
    Disjoint (contacts G R a) (shift (contacts G R a) 1) := by
  rw [disjoint_left]
  intro i atI prev
  have h := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G R large a off avoid
  let j := i-1
  have atJ : j∈contacts G R a := shifted.mp prev
  have p : cycleStep (index j) 1=index i := by
    rw [index_step, Nat.cast_one]
    change index ((i-1)+1)=index i
    rw [sub_add_cancel]
  have jContact := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atI)
  exact h _ jContact (p.symm ▸ iContact)

theorem cross (large : 3 ≤ rim) (G : Graph (rim+2)) (R : Rim G rim) (a b : Fin (rim+2))
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬G.ContainsCycle (rim+1)) :
    Disjoint (shift (contacts G R a) 2) (contacts G R b) := by
  rw [disjoint_left]
  intro i fromA fromB
  have h := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.noTwo)
    G R large a b diff ao bo ab avoid
  let j := i-2
  have atJ : j∈contacts G R a := shifted.mp fromA
  have p : cycleStep (index j) 2=index i := by
    rw [index_step, Nat.cast_ofNat]
    change index ((i-2)+2)=index i
    rw [sub_add_cancel]
  have jContact := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp fromB)
  exact h _ jContact (p.symm ▸ iContact)

noncomputable def deg (G : Graph (rim+2)) (x : Fin (rim+2)) : Nat :=
  (relation G).degreeIn (List.finRange (rim+2)) x

noncomputable def rimDeg (G : Graph (rim+2)) (R : Rim G rim) (i : (ZMod rim)) : Nat :=
  deg G (R.vertices (index i))

theorem weight_eq (G : Graph (rim+2)) (R : Rim G rim) (a b : Fin (rim+2))
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) :
    (deg G a + deg G b)=(contacts G R a).card+(contacts G R b).card+2 := by
  classical
  let H := relation G
  have all := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R rfl a b diff ao bo
  have payment (x : Fin (rim+2)) (p : H.degreeIn [a,b] x=1) :
    deg G x=(contacts G R x).card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj x z))
    change deg G x=H.degreeIn ([a,b]++(List.finRange rim).map R.vertices) x at list
    rw [list,H.degreeIn_append,p]
    change 1+(relation G).degreeIn ((List.finRange rim).map R.vertices) x=_
    rw [(nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.degree) G R x,
      corresponding,card_map,Nat.add_comm]
  have pa := payment a (by simp [RamseyC9.Graph.degreeIn, H.loopless a, show H.Adj a b from ab])
  have pb := payment b (by simp [RamseyC9.Graph.degreeIn, H.loopless b,
    show H.Adj b a from H.symmetric ab])
  change deg G a+deg G b=_
  omega

theorem edge_sum (G : Graph (rim+2)) (R : Rim G rim) (a b : Fin (rim+2))
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices) :
    2*G.edgeCount = (∑ i, rimDeg G R i) + (deg G a + deg G b) := by
  classical
  let H := relation G
  have all := (nearQuarterOutsideFact% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R rfl a b diff ao bo
  have sum := (all.map (deg G)).sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at sum
  have handshake := H.degree_sum (List.finRange (rim+2))
  rw [H.edgeCountIn_finRange] at handshake
  change ((List.finRange (rim+2)).map (deg G)).sum=2*H.edgeCount at handshake
  rw [show H.edgeCount=G.edgeCount from edge_count G] at handshake
  have fin : ((List.finRange rim).map (deg G ∘ R.vertices)).sum =
      ∑ i : Fin rim, (deg G ∘ R.vertices) i := by
    rw [sum_list_map_count]
    have cover : (List.finRange rim).toFinset=univ := by ext i;simp
    have one (i : Fin rim) : List.count i (List.finRange rim)=1 :=
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
    simp [cover,one]
  have zz := coords.sum_comp (deg G ∘ R.vertices)
  change (∑ i, rimDeg G R i)=_ at zz
  rw [handshake,fin,←zz] at sum
  change 2*G.edgeCount=deg G a+deg G b+0+(∑ i, rimDeg G R i) at sum
  change 2*G.edgeCount=(_ : Nat)+ (deg G a+deg G b)
  omega

theorem cross_negative (large : 3 ≤ rim) (G : Graph (rim+2)) (R : Rim G rim) (a b : Fin (rim+2))
    (diff : a ≠ b) (ao : a ∉ Set.range R.vertices) (bo : b ∉ Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬ G.ContainsCycle (rim+1)) :
    Disjoint (shift (contacts G R a) (-2)) (contacts G R b) := by
  have positive := cross large G R b a diff.symm bo ao ((relation G).symmetric ab) avoid
  have reverse := disjoint_shift positive (-2)
  rw [shift_add, show (2:ZMod rim)+(-2)=0 by ring, shift_zero] at reverse
  exact reverse.symm

theorem low_pair (large : 38 ≤ rim) (G : Graph (rim+2)) (R : Rim G rim) (a b : Fin (rim+2))
    (diff : a ≠ b) (ao : a ∉ Set.range R.vertices) (bo : b ∉ Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬ G.ContainsCycle (rim+1))
    (weight : deg G a + deg G b = rim-1)
    (general : ∀ i, rimDeg G R (i+1)+rimDeg G R (i+2) ≤ rim+2)
    (cheap : ∀ i ∈ exchangeable (contacts G R a) (contacts G R b),
      rimDeg G R (i+1)+rimDeg G R (i+2) ≤ rim-1)
    (dense : (rim+1)*(rim+1)+4 < 4*G.edgeCount) : False := by
  have actual := edge_sum G R a b diff ao bo
  have card := weight_eq G R a b diff ao bo ab
  have mass : (contacts G R a).card+(contacts G R b).card = rim-3 := by omega
  have tally : 4*G.edgeCount = 2*((∑ i, rimDeg G R i) + (rim-1)) := by omega
  exact low_sum_incompatible large (separated (by omega) G R a ao avoid)
    (separated (by omega) G R b bo avoid) (cross (by omega) G R a b diff ao bo ab avoid)
    (cross (by omega) G R b a diff.symm bo ao ((relation G).symmetric ab) avoid)
    mass general cheap tally dense

#print axioms low_pair
end Erdos556External.NearQuarterRimContacts
