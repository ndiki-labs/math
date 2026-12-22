module
import all EvenTracePath
import all EvenDeficitBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
Add a new contact to a traced path through a fresh edge in the
shore. The connector uses at most two other fresh shore vertices. -/
namespace Erdos556External.EvenTraceAnchors

open RamseyC9 Finset EvenTracePath
open scoped Classical
set_option autoImplicit false

private theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (A.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

private theorem count {n : Nat} (G : Graph n) (A reserved : Finset (Fin n))
    {b : Fin n} {delta used : Nat}
    (size : reserved.card≤used+2) (includeB : b∈reserved)
    (adjacent : delta≤G.degreeIn A.toList b) :
    delta-used-1≤((A.filter (G.Adj b)) \ reserved).card := by
  classical
  have inclusion : reserved ∩ A.filter (G.Adj b) ⊆ reserved.erase b := by
    intro v h
    obtain ⟨inside,edge⟩ := mem_inter.mp h
    have link := (mem_filter.mp edge).2
    exact mem_erase.mpr ⟨fun eq => G.loopless _ (eq ▸ link),inside⟩
  have upper := card_le_card inclusion
  rw [card_erase_of_mem includeB] at upper
  rw [degree_card] at adjacent
  rw [card_sdiff]
  omega

private noncomputable def extend {n : Nat} {G : Graph n} {U T : Finset (Fin n)} {a b c : Fin n}
    (P : Trace G (U∪T) a b) (outU : c∉U) (outT : c∉T) (edge : G.Adj b c) :
    Trace G ((insert c U)∪T) a c := by
  classical
  have fresh : c∉U∪T := fun h => (mem_union.mp h).elim outU outT
  have same : insert c (U∪T) = insert c U ∪ T := by
    ext v
    simp
  exact same ▸ P.snoc fresh edge

theorem recruit {n : Nat} (G : Graph n) (A U T : Finset (Fin n))
    {a b x y z : Fin n} (P : Trace G (U∪T) a b)
    (within : U ⊆ A) (separate : Disjoint A T)
    (lastOn : b∈U) (xOn : x∈A) (yOn : y∈A) (newX : x∉U) (newY : y∉U)
    (xy : x≠y) (zOut : z∉A) (zFresh : z∉T)
    (zx : G.Adj z x) (zy : G.Adj z y)
    {delta : Nat} (minimum : ∀ v∈A,delta≤G.degreeIn A.toList v)
    (bill : (EdgeDeficitBudget.missing G).edgeCountIn A.toList <
      (delta-U.card-1)*(delta-U.card-1)) :
    ∃ U'⊆A, U'.card≤U.card+4 ∧ Nonempty (Trace G (U'∪insert z T) a y) := by
  classical
  let Z := insert x (insert y U)
  let L := A.filter (G.Adj b) \ Z
  let R := A.filter (G.Adj x) \ Z
  have sizeZ : Z.card≤U.card+2 := by
    apply (card_insert_le _ _).trans
    have step := card_insert_le y U
    omega
  have xZ : x∈Z := mem_insert_self _ _
  have bZ : b∈Z := mem_insert_of_mem (mem_insert_of_mem lastOn)
  have left : L⊆A := fun v hv=>(mem_filter.mp (mem_sdiff.mp hv).1).1
  have right : R⊆A := fun v hv=>(mem_filter.mp (mem_sdiff.mp hv).1).1
  have lc : delta-U.card-1≤L.card := count G A Z sizeZ bZ (minimum b (within lastOn))
  have rc : delta-U.card-1≤R.card := count G A Z sizeZ xZ (minimum x xOn)
  have room := bill.trans_le (Nat.mul_le_mul lc rc)
  have finish {W : Finset (Fin n)} (Q : Trace G (W∪T) a x)
      (contained : W⊆A) (small : W.card≤U.card+3) (free : y∉W) :
      ∃ U'⊆A, U'.card≤U.card+4 ∧ Nonempty (Trace G (U'∪insert z T) a y) := by
    have newZ : z∉W∪T := fun h => (mem_union.mp h).elim (fun inz=>zOut (contained inz)) zFresh
    have apartYZ : y≠z := fun eq=>zOut (eq ▸ yOn)
    have notT : y∉T := disjoint_left.mp separate yOn
    have available : y∉insert z (W∪T) :=
      fun h => (mem_insert.mp h).elim apartYZ (fun old=>(mem_union.mp old).elim free notT)
    let Q' := (Q.snoc newZ (G.symmetric zx)).snoc available zy
    have support : insert y (insert z (W∪T)) = insert y W ∪ insert z T := by
      ext v
      simp [or_left_comm,or_comm]
    have quad := card_insert_le y W
    refine ⟨insert y W,?_,by omega,⟨support ▸ Q'⟩⟩
    exact fun v hv=>(mem_insert.mp hv).elim (fun eq=>eq.symm ▸ yOn) (fun old=>contained old)
  rcases EvenDeficitBridge.join G left right room with ⟨w,inL,inR⟩ | ⟨u,inL,v,inR,uv⟩
  · have wOn := left inL
    have wZ := (mem_sdiff.mp inL).2
    have bw := (mem_filter.mp (mem_sdiff.mp inL).1).2
    have xw := (mem_filter.mp (mem_sdiff.mp inR).1).2
    have wU : w∉U := fun h=>wZ (mem_insert_of_mem (mem_insert_of_mem h))
    have wnX : w≠x := fun eq=>wZ (eq.symm ▸ xZ)
    have wnY : w≠y := fun eq=>wZ (eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    let Q := extend P wU (disjoint_left.mp separate wOn) bw
    have nextX : x∉insert w U := fun h => (mem_insert.mp h).elim (fun eq=>wnX eq.symm) newX
    let H := extend Q nextX (disjoint_left.mp separate xOn) (G.symmetric xw)
    have count1 := card_insert_le w U
    have count2 := card_insert_le x (insert w U)
    refine finish H ?_ (by omega) ?_
    · intro p hp
      rcases mem_insert.mp hp with eq|rest
      · exact eq.symm ▸ xOn
      exact (mem_insert.mp rest).elim (fun eq=>eq.symm ▸ wOn) (fun e=>within e)
    · intro h
      rcases mem_insert.mp h with eq|rest
      · exact xy eq.symm
      exact (mem_insert.mp rest).elim (fun eq=>wnY eq.symm) newY
  · have uOn := left inL
    have vOn := right inR
    have uZ := (mem_sdiff.mp inL).2
    have vZ := (mem_sdiff.mp inR).2
    have bu := (mem_filter.mp (mem_sdiff.mp inL).1).2
    have xv := (mem_filter.mp (mem_sdiff.mp inR).1).2
    have uU : u∉U := fun h=>uZ (mem_insert_of_mem (mem_insert_of_mem h))
    have vU : v∉U := fun h=>vZ (mem_insert_of_mem (mem_insert_of_mem h))
    have unX : u≠x := fun eq=>uZ (eq.symm ▸ xZ)
    have vnX : v≠x := fun eq=>vZ (eq.symm ▸ xZ)
    have unY : u≠y := fun eq=>uZ (eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    have vnY : v≠y := fun eq=>vZ (eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    have different : v≠u := fun eq=>G.loopless _ (eq ▸ uv)
    let Q := extend P uU (disjoint_left.mp separate uOn) bu
    have nextV : v∉insert u U := fun h => (mem_insert.mp h).elim different vU
    let R' := extend Q nextV (disjoint_left.mp separate vOn) uv
    have nextX : x∉insert v (insert u U) := by
      intro h
      rcases mem_insert.mp h with eq|rest
      · exact vnX eq.symm
      exact (mem_insert.mp rest).elim (fun eq=>unX eq.symm) newX
    let H := extend R' nextX (disjoint_left.mp separate xOn) (G.symmetric xv)
    have count1 := card_insert_le u U
    have count2 := card_insert_le v (insert u U)
    have count3 := card_insert_le x (insert v (insert u U))
    refine finish H ?_ (by omega) ?_
    · intro p hp
      rcases mem_insert.mp hp with eq|rest
      · exact eq.symm ▸ xOn
      rcases mem_insert.mp rest with eq|last
      · exact eq.symm ▸ vOn
      exact (mem_insert.mp last).elim (fun eq=>eq.symm ▸ uOn) (fun e=>within e)
    · intro h
      rcases mem_insert.mp h with eq|rest
      · exact xy eq.symm
      rcases mem_insert.mp rest with eq|last
      · exact vnY eq.symm
      exact (mem_insert.mp last).elim (fun eq=>unY eq.symm) newY

#print axioms recruit

end Erdos556External.EvenTraceAnchors
