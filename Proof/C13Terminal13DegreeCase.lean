module
public meta import Lean.PrivateName
import all C13Terminal13Saturation

/-! Christian Hissibini, private. At the final thirteen-vertex order,
select a missing pair with maximum degree sum. The intermediate small
degrees contradict its actual edge budget. -/
namespace Erdos556External.C13Terminal13DegreeCase

open RamseyC9
open scoped Classical
set_option autoImplicit false

private noncomputable abbrev degree (G : Graph 13) (v : Fin 13) : Nat := G.degreeIn (List.finRange 13) v

noncomputable def low (G : Graph 13) (d : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v=>degree G v≤d)

private theorem erase_rows {n : Nat} (G : Graph n) (r : Nat) (D xs : List (Fin n))
    (different : D.Nodup) (inside : D⊆xs) (once : xs.Nodup)
    (rows : ∀ v∈D,G.degreeIn xs v≤r) :
    ∃ ys : List (Fin n),ys.Nodup ∧ ys.length+D.length=xs.length ∧
      G.edgeCountIn xs≤G.edgeCountIn ys+r*D.length := by
  classical
  induction D generalizing xs with
  | nil => exact ⟨xs,once,by simp,by simp⟩
  | cons x tail ih =>
    have inHost : x∈xs := inside List.mem_cons_self
    have data := List.nodup_cons.mp different
    have retained : tail⊆xs.erase x := by
      intro v member
      exact once.mem_erase_iff.mpr
        ⟨fun eq=>data.1 (eq ▸ member),inside (List.mem_cons_of_mem _ member)⟩
    have newRows (v : Fin n) (member : v∈tail) : G.degreeIn (xs.erase x) v≤r :=
      (G.degreeIn_le_of_subset (once.erase x) List.erase_subset v).trans
        (rows v (List.mem_cons_of_mem _ member))
    obtain ⟨ys,unique,size,bound⟩ := ih (xs.erase x) data.2 retained (once.erase x) newRows
    have removed := List.length_erase_of_mem inHost
    have stock := List.length_pos_of_mem inHost
    have count := G.edgeCountIn_erase inHost
    have row := rows x List.mem_cons_self
    refine ⟨ys,unique,?_,?_⟩
    · simp only [List.length_cons]
      omega
    simp only [List.length_cons,Nat.mul_succ]
    omega

macro "terminal13Bound%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.KopylovCore name.getId))

private theorem cap (G : Graph 13) {r : Nat} (many : r≤(low G r).card) :
    G.edgeCount≤r*r+Nat.choose (13-r) 2 := by
  classical
  obtain ⟨S,subset,card⟩ := Finset.exists_subset_card_eq many
  let D := S.toList
  have count : D.length=r := by simpa [D] using card
  have rows (v : Fin 13) (member : v∈D) : G.degreeIn (List.finRange 13) v≤r := by
    have selected : v∈S := by simpa [D] using member
    exact (Finset.mem_filter.mp (subset selected)).2
  obtain ⟨ys,once,size,bound⟩ := erase_rows G r D (List.finRange 13)
    (Finset.nodup_toList _) (fun v _=>List.mem_finRange v) (List.nodup_finRange 13) rows
  rw [G.edgeCountIn_finRange,count] at bound
  have size' : ys.length=13-r := by simp [count] at size;omega
  have complete := (terminal13Bound% Erdos556External.KopylovCore.complete_list_bound) G ys
  rw [size'] at complete
  omega

private theorem missing_pair (G : Graph 13) (ceiling : ¬G.HasCycleAtLeast 13) :
    ∃ x y : Fin 13,x≠y ∧ ¬G.Adj x y := by
  by_contra! none
  apply ceiling
  refine ⟨13,by decide,id,fun _ _ h=>h,?_⟩
  intro i
  apply none i (cycleStep i 1)
  intro same
  have equal := congrArg Fin.val same
  change i.val=(i.val+1)%13 at equal
  have hi := i.isLt
  omega

private theorem complement_count (G : Graph 13) (y : Fin 13) :
    ((Finset.univ : Finset (Fin 13)).filter (fun z=>y≠z ∧ ¬G.Adj y z)).card=12-degree G y := by
  classical
  let J := C13StabilityOnColourBlocks.actual G
  have physical : J.degree y=degree G y := by
    have equal : ((List.finRange 13).filter (fun z=>decide (G.Adj y z))).toFinset=J.neighborFinset y := by
      ext z
      simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,SimpleGraph.mem_neighborFinset]
      rfl
    have counted := congrArg Finset.card equal
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange 13).filter _),
      J.card_neighborFinset_eq_degree,←List.countP_eq_length_filter] at counted
    exact counted.symm
  have matchSets : ((Finset.univ : Finset (Fin 13)).filter (fun z=>y≠z ∧ ¬G.Adj y z))=
      Jᶜ.neighborFinset y := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    rfl
  rw [matchSets,Jᶜ.card_neighborFinset_eq_degree,J.degree_compl,physical,Fintype.card_fin]

theorem cases (G : Graph 13) (two : G.IsTwoConnected)
    (ceiling : ¬G.HasCycleAtLeast 13) (dense : 53<G.edgeCount)
    (closed : ∀ x y : Fin 13,x≠y → ¬G.Adj x y → degree G x+degree G y≤12) :
    2≤(low G 2).card ∨ 3≤(low G 3).card ∨ 7≤(low G 6).card := by
  classical
  let M := (Finset.univ : Finset (Fin 13 × Fin 13)).filter (fun xy=>xy.1≠xy.2 ∧ ¬G.Adj xy.1 xy.2)
  let D (xy : Fin 13 × Fin 13) := degree G xy.1+degree G xy.2
  obtain ⟨a,b,different,missing⟩ := missing_pair G ceiling
  have existsMissing : M.Nonempty := ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,missing⟩⟩
  obtain ⟨⟨u,v⟩,inside,maximal⟩ := Finset.exists_max_image M D existsMissing
  obtain ⟨ne,none⟩ := (Finset.mem_filter.mp inside).2
  have selected : ∃ x y : Fin 13,x≠y ∧ ¬G.Adj x y ∧ degree G x≤degree G y ∧
      (∀ z,y≠z → ¬G.Adj y z → degree G z≤degree G x) := by
    by_cases sorted : degree G u≤degree G v
    · refine ⟨u,v,ne,none,sorted,?_⟩
      intro z diff absent
      have h := maximal (v,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff,absent⟩)
      dsimp [D] at h
      omega
    refine ⟨v,u,ne.symm,fun e=>none (G.symmetric e),by omega,?_⟩
    intro z diff absent
    have h := maximal (u,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff,absent⟩)
    dsimp [D] at h
    omega
  obtain ⟨x,y,ne,none,sorted,lowOthers⟩ := selected
  let r := degree G x
  have sum := closed x y ne none
  have min : 2≤degree G x := (terminal13Bound% Erdos556External.KopylovCore.minimum_two) two x
  have limited : r≤6 := by dsimp only [r];omega
  let S := (Finset.univ : Finset (Fin 13)).filter (fun z=>y≠z ∧ ¬G.Adj y z)
  have sub : S⊆low G r := fun z mem=>by
    have pair := (Finset.mem_filter.mp mem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lowOthers z pair.1 pair.2⟩
  have count : S.card=12-degree G y := complement_count G y
  have atLeast : r≤(low G r).card := by
    have h := Finset.card_le_card sub
    dsimp only [r] at *
    omega
  have options : r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by dsimp only [r] at *;omega
  rcases options with small|small|four|five|six
  · rw [small] at atLeast
    exact Or.inl atLeast
  · rw [small] at atLeast
    exact Or.inr (Or.inl atLeast)
  · rw [four] at atLeast
    have budget := cap G atLeast
    norm_num [Nat.choose] at budget
    omega
  · rw [five] at atLeast
    have budget := cap G atLeast
    norm_num [Nat.choose] at budget
    omega
  have other : degree G y=6 := by change degree G x=6 at six;omega
  have extend : insert y S⊆low G 6 := by
    rintro z member
    rcases Finset.mem_insert.mp member with rfl|inside
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have retained := sub inside
    rwa [six] at retained
  have absent : y∉S := by simp [S]
  have expanded := Finset.card_le_card extend
  rw [Finset.card_insert_of_notMem absent,count,other] at expanded
  exact Or.inr (Or.inr expanded)

#print axioms cases
end Erdos556External.C13Terminal13DegreeCase
