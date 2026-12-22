module
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. The four disjoint sets and the
protected interval in the actual shortest long return at a ten-clique. -/
namespace Erdos556External.C13CliqueTenLongPartition

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenLongGeometry
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}

noncomputable def cliqueSet (f : Fin 10 ↪ Fin n) : Finset (Fin n) := Finset.univ.map f

noncomputable def exteriorSet (f : Fin 10 ↪ Fin n) : Finset (Fin n) := (cliqueSet f)ᶜ

def pathLabel (M : Shortest G f 2) : Fin (M.length+1) ↪ Fin n :=
  ⟨M.route.path.vertex,M.route.path.injective⟩

noncomputable def onPath (M : Shortest G f 2) : Finset (Fin n) := Finset.univ.map (pathLabel M)

noncomputable def middleSet (M : Shortest G f 2) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin (M.length+1))).filter (fun i=>2 ≤ i.val ∧ i.val+2≤M.length)).map (pathLabel M)

noncomputable def marked (G : Graph n) (f : Fin 10 ↪ Fin n) : Finset (Fin n) :=
  (exteriorSet f).filter (fun x=>Multiple G f x)

noncomputable def retained (M : Shortest G f 2) : Finset (Fin n) :=
  onPath M \ marked G f

noncomputable def other (M : Shortest G f 2) : Finset (Fin n) :=
  exteriorSet f \ (onPath M∪marked G f)

theorem in_clique (x : Fin n) : x∈cliqueSet f ↔ x∈Set.range f := by
  simp [cliqueSet,Set.mem_range]

theorem outside_clique (x : Fin n) : x∈exteriorSet f ↔ x∉Set.range f := by
  classical
  simp [exteriorSet,in_clique]

theorem in_path (M : Shortest G f 2) (x : Fin n) : x∈onPath M ↔ x∈Set.range M.route.path.vertex := by
  simp [onPath,pathLabel,Set.mem_range]

theorem in_marked (x : Fin n) : x∈marked G f ↔ x∉Set.range f ∧ Multiple G f x := by
  classical
  simp [marked,outside_clique]

theorem in_protected (M : Shortest G f 2) (x : Fin n) :
    x∈middleSet M ↔ ∃ i : Fin (M.length+1),2 ≤ i.val ∧ i.val+2≤M.length ∧ M.route.path.vertex i=x := by
  simp [middleSet,pathLabel,and_assoc]

theorem onPath_exterior (M : Shortest G f 2) : onPath M⊆exteriorSet f := by
  intro x hx
  obtain ⟨i,meet⟩ := (in_path M x).mp hx
  exact (outside_clique x).mpr (meet ▸ M.route.exterior i)

theorem protected_exterior (M : Shortest G f 2) : middleSet M⊆exteriorSet f := by
  intro x hx
  obtain ⟨i,_,_,h⟩ := (in_protected M x).mp hx
  exact (outside_clique x).mpr (h ▸ M.route.exterior i)

theorem partition (M : Shortest G f 2) :
    let K := cliqueSet f
    let X := marked G f
    let P := retained M
    let W := other M
    Disjoint K X ∧ Disjoint K P ∧ Disjoint K W ∧ Disjoint X P ∧ Disjoint X W ∧ Disjoint P W ∧
      ((K∪X)∪P)∪W=Finset.univ ∧ (X∪P)∪W=exteriorSet f := by
  classical
  intro K X P W
  have all (x : Fin n) :
      (x∈K ↔ x∈Set.range f) ∧ (x∈X ↔ x∉Set.range f ∧ Multiple G f x) ∧
      (x∈P ↔ x∈Set.range M.route.path.vertex ∧ ¬Multiple G f x) ∧
      (x∈W ↔ x∉Set.range f ∧ x∉Set.range M.route.path.vertex ∧ ¬Multiple G f x) := by
    have yes : x∈Set.range M.route.path.vertex → x∉Set.range f := by
      rintro ⟨i,rfl⟩
      exact M.route.exterior i
    refine ⟨in_clique x,in_marked x,?_,?_⟩
    · simp only [P,retained,Finset.mem_sdiff,in_path,in_marked]
      tauto
    simp only [W,other,Finset.mem_sdiff,Finset.mem_union,outside_clique,in_path,in_marked]
    tauto
  have kp (x : Fin n) : x∈P→x∉K := by
    intro hp
    obtain ⟨i,eq⟩ := (all x).2.2.1.mp hp |>.1
    exact fun k=>M.route.exterior i (eq.symm ▸ (all x).1.mp k)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun {x} k y=>((all x).2.1.mp y).1 ((all x).1.mp k))
  · exact Finset.disjoint_left.mpr (fun {x} k p=>kp x p k)
  · exact Finset.disjoint_left.mpr (fun {x} k w=>((all x).2.2.2.mp w).1 ((all x).1.mp k))
  · exact Finset.disjoint_left.mpr (fun {x} y p=>((all x).2.2.1.mp p).2 ((all x).2.1.mp y).2)
  · exact Finset.disjoint_left.mpr (fun {x} y w=>((all x).2.2.2.mp w).2.2 ((all x).2.1.mp y).2)
  · exact Finset.disjoint_left.mpr (fun {x} p w=>((all x).2.2.2.mp w).2.1 ((all x).2.2.1.mp p).1)
  · ext x
    simp only [Finset.mem_union,Finset.mem_univ,iff_true,(all x).1,(all x).2.1,(all x).2.2.1,(all x).2.2.2]
    tauto
  ext x
  have separate : x∈Set.range M.route.path.vertex → x∉Set.range f := by
    rintro ⟨i,rfl⟩
    exact M.route.exterior i
  simp only [Finset.mem_union,outside_clique,(all x).2.1,(all x).2.2.1,(all x).2.2.2]
  tauto

theorem size_clique : (cliqueSet f).card=10 := by simp [cliqueSet]

theorem size_exterior : (exteriorSet f).card=n-10 := by
  classical
  rw [exteriorSet,Finset.card_compl,Fintype.card_fin,size_clique]

theorem size_path (M : Shortest G f 2) : (onPath M).card=M.length+1 := by
  simp [onPath]

theorem size_protected (M : Shortest G f 2) (long : 11≤M.length) :
    (middleSet M).card=M.length-3 := by
  classical
  let S := (Finset.univ : Finset (Fin (M.length+1))).filter (fun i=>2 ≤ i.val ∧ i.val+2≤M.length)
  have eq : S.image Fin.val=Finset.Icc 2 (M.length-2) := by
    ext x
    simp only [Finset.mem_image,Finset.mem_Icc,Finset.mem_filter,Finset.mem_univ,true_and,S]
    constructor
    · rintro ⟨i,⟨left,right⟩,rfl⟩
      exact ⟨left,by omega⟩
    rintro ⟨lo,hi⟩
    refine ⟨⟨x,by omega⟩,⟨lo,?_⟩,rfl⟩
    change x+2≤M.length
    omega
  have count := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at count
  change (S.map (pathLabel M)).card=M.length-3
  rw [Finset.card_map,count]
  omega

theorem endpoint_count (M : Shortest G f 2) (long : 11≤M.length) :
    let S := onPath M∩marked G f
    S.card≤2 ∧ (S.card=2 → Multiple G f M.route.x ∧ Multiple G f M.route.y) := by
  classical
  intro S
  have endSub : S⊆{M.route.x,M.route.y} := by
    intro z hz
    obtain ⟨meet,mark⟩ := Finset.mem_inter.mp hz
    obtain ⟨i,rfl⟩ := (in_path M z).mp meet
    have endpoint : i.val=0 ∨ i.val=M.length := by
      by_contra! inner
      have room := i.isLt
      exact no_internal_multiple M long i (by omega) (by omega) ((in_marked _).mp mark).2
    rcases endpoint with h|h
    · have hi : i=(0 : Fin (M.length+1)) := Fin.ext h
      have atZero : M.route.path.vertex (0 : Fin (M.length+1))=M.route.x := M.route.path.first
      rw [hi,atZero]
      exact Finset.mem_insert_self _ _
    have hi : i=Fin.last M.length := Fin.ext h
    rw [hi,M.route.path.last]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have cap := Finset.card_le_card endSub
  refine ⟨cap.trans ((Finset.card_insert_le _ _).trans (by simp)),?_⟩
  intro two
  have all : S={M.route.x,M.route.y} := Finset.eq_of_subset_of_card_le endSub (by
    rw [two]
    exact (Finset.card_insert_le _ _).trans (by simp))
  have left : M.route.x∈S := by rw [all];simp
  have right : M.route.y∈S := by rw [all];simp
  exact ⟨((in_marked _).mp (Finset.mem_inter.mp left).2).2,
    ((in_marked _).mp (Finset.mem_inter.mp right).2).2⟩

#print axioms partition
#print axioms size_protected
#print axioms endpoint_count
end Erdos556External.C13CliqueTenLongPartition
