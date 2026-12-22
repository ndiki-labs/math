module
import all C13CliqueSevenLongGeometry

/-! Christian Hissibini, private. Among the ten possible chord
positions of the shortest return at a seven-clique, at least two are absent. -/
namespace Erdos556External.C13CliqueSevenChordBudget

open RamseyC12 C13CliqueRestrictedEar
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

def left (M : Shortest G f 5) (long : 11≤M.length) (i : Fin 4) : Fin (M.length+1) :=
  ⟨i.val,by have := i.isLt;omega⟩

def right (M : Shortest G f 5) (i : Fin 4) : Fin (M.length+1) :=
  ⟨M.length-i.val,by omega⟩

def touch (M : Shortest G f 5) (long : 11≤M.length) (i j : Fin 4) : Prop :=
  G.adj (M.route.path.vertex (left M long i)) (M.route.path.vertex (right M j))=true

private instance (M : Shortest G f 5) (long : 11≤M.length) (i j : Fin 4) :
    Decidable (touch M long i j) := by unfold touch;infer_instance

def possible : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun z=>z.1.val+z.2.val≤3)

def present (M : Shortest G f 5) (long : 11≤M.length) : Finset (Fin 4 × Fin 4) :=
  possible.filter (fun z=>touch M long z.1 z.2)

private theorem cannot {M : Shortest G f 5} (long : 11≤M.length)
    (w : Fin 6→Fin (M.length+1)) (once : Function.Injective w)
    (first : w 0=0) (last : w (Fin.last 5)=Fin.last M.length)
    (edges : ∀ i : Fin 5,G.adj (M.route.path.vertex (w i.castSucc)) (M.route.path.vertex (w i.succ))=true) :
    False := by
  let Q := M.route.path
  let path : (relation G).SimplePath 5 M.route.x M.route.y :=
    ⟨Q.vertex∘w,Q.injective.comp once,by
      change Q.vertex (w 0)=M.route.x
      rw [first]
      exact Q.first,by
      change Q.vertex (w (Fin.last 5))=M.route.y
      rw [last]
      exact Q.last,edges⟩
  have outcome := M.minimal 5 (by decide)
    ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,M.route.first,M.route.last,path,
      fun i=>M.route.exterior (w i)⟩
  omega

private theorem consecutive_right {M : Shortest G f 5} (i j : Fin 4)
    (step : (right M i).val+1=(right M j).val) :
    G.adj (M.route.path.vertex (right M i)) (M.route.path.vertex (right M j))=true := by
  let k : Fin M.length := ⟨(right M i).val,by have := (right M j).isLt;omega⟩
  have ki : k.castSucc=right M i := Fin.ext rfl
  have kj : k.succ=right M j := Fin.ext step
  have hit := M.route.path.consecutive k
  exact ki ▸ kj ▸ hit

private theorem first_pattern (M : Shortest G f 5) (long : 11≤M.length)
    (a : touch M long 0 2) (b : touch M long 1 1) (c : touch M long 2 0) : False := by
  let w : Fin 6→Fin (M.length+1) := ![left M long 0,right M 2,right M 1,left M long 1,left M long 2,right M 0]
  have once : Function.Injective w := by
    intro i j eq
    have val := congrArg Fin.val eq
    fin_cases i <;> fin_cases j <;> simp [w,left,right] at val ⊢ <;> omega
  apply cannot long w once rfl (Fin.ext (by simp [w,right]))
  intro i
  fin_cases i
  · exact a
  · exact consecutive_right 2 1 (by simp [right];omega)
  · exact (G.symm _ _).trans b
  · exact M.route.path.consecutive ⟨1,by omega⟩
  exact c

private theorem second_pattern (M : Shortest G f 5) (long : 11≤M.length)
    (a : touch M long 0 3) (b : touch M long 1 2) (c : touch M long 2 0) : False := by
  let w : Fin 6→Fin (M.length+1) := ![left M long 0,right M 3,right M 2,left M long 1,left M long 2,right M 0]
  have once : Function.Injective w := by
    intro i j eq
    have val := congrArg Fin.val eq
    fin_cases i <;> fin_cases j <;> simp [w,left,right] at val ⊢ <;> omega
  apply cannot long w once rfl (Fin.ext (by simp [w,right]))
  intro i
  fin_cases i
  · exact a
  · exact consecutive_right 3 2 (by simp [right];omega)
  · exact (G.symm _ _).trans b
  · exact M.route.path.consecutive ⟨1,by omega⟩
  exact c

private theorem third_pattern (M : Shortest G f 5) (long : 11≤M.length)
    (a : touch M long 1 1) (b : touch M long 2 1) (c : touch M long 3 0) : False := by
  let w : Fin 6→Fin (M.length+1) := ![left M long 0,left M long 1,right M 1,left M long 2,left M long 3,right M 0]
  have once : Function.Injective w := by
    intro i j eq
    have val := congrArg Fin.val eq
    fin_cases i <;> fin_cases j <;> simp [w,left,right] at val ⊢ <;> omega
  apply cannot long w once rfl (Fin.ext (by simp [w,right]))
  intro i
  fin_cases i
  · exact M.route.path.consecutive ⟨0,by omega⟩
  · exact a
  · exact (G.symm _ _).trans b
  · exact M.route.path.consecutive ⟨2,by omega⟩
  exact c

private def A : Finset (Fin 4 × Fin 4) := {(0,2),(1,1),(2,0)}
private def B : Finset (Fin 4 × Fin 4) := {(0,3),(1,2),(2,0)}
private def C : Finset (Fin 4 × Fin 4) := {(1,1),(2,1),(3,0)}

private theorem disjoint_three : A∩B∩C=∅ := by decide +kernel

private theorem in_possible : A⊆possible ∧ B⊆possible ∧ C⊆possible := by decide +kernel

theorem paid (M : Shortest G f 5) (long : 11≤M.length) : (present M long).card≤8 := by
  classical
  let E := present M long
  let D := possible \ E
  have real : E⊆possible := Finset.filter_subset _ _
  have full : E∪D=possible := Finset.union_sdiff_of_subset real
  have split : Disjoint E D := Finset.disjoint_left.mpr (fun _ h₁ h₂=>(Finset.mem_sdiff.mp h₂).2 h₁)
  have card := Finset.card_union_of_disjoint split
  rw [full,show possible.card=10 by decide +kernel] at card
  by_contra! many
  have one : D.card≤1 := by change 8<E.card at many;omega
  have missingA : ¬A⊆E := by
    intro sub
    exact first_pattern M long ((Finset.mem_filter.mp (sub (by decide : (0,2)∈A))).2)
      ((Finset.mem_filter.mp (sub (by decide : (1,1)∈A))).2)
      ((Finset.mem_filter.mp (sub (by decide : (2,0)∈A))).2)
  have missingB : ¬B⊆E := by
    intro sub
    exact second_pattern M long ((Finset.mem_filter.mp (sub (by decide : (0,3)∈B))).2)
      ((Finset.mem_filter.mp (sub (by decide : (1,2)∈B))).2)
      ((Finset.mem_filter.mp (sub (by decide : (2,0)∈B))).2)
  have missingC : ¬C⊆E := by
    intro sub
    exact third_pattern M long ((Finset.mem_filter.mp (sub (by decide : (1,1)∈C))).2)
      ((Finset.mem_filter.mp (sub (by decide : (2,1)∈C))).2)
      ((Finset.mem_filter.mp (sub (by decide : (3,0)∈C))).2)
  obtain ⟨a,ha,aMiss⟩ := Finset.not_subset.mp missingA
  obtain ⟨b,hb,bMiss⟩ := Finset.not_subset.mp missingB
  obtain ⟨c,hc,cMiss⟩ := Finset.not_subset.mp missingC
  have aD : a∈D := Finset.mem_sdiff.mpr ⟨in_possible.1 ha,aMiss⟩
  have bD : b∈D := Finset.mem_sdiff.mpr ⟨in_possible.2.1 hb,bMiss⟩
  have cD : c∈D := Finset.mem_sdiff.mpr ⟨in_possible.2.2 hc,cMiss⟩
  have eqB := Finset.card_le_one.mp one a aD b bD
  have eqC := Finset.card_le_one.mp one a aD c cD
  have overlap := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha,eqB.symm ▸ hb⟩,eqC.symm ▸ hc⟩
  exact Finset.notMem_empty a (disjoint_three ▸ overlap)

#print axioms paid
end Erdos556External.C13CliqueSevenChordBudget
