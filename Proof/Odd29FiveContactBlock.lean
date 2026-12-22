module
import all Odd35LocalRoute

namespace Erdos556External.Odd29FiveContactBlock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open scoped Classical BigOperators
set_option autoImplicit false
universe u

structure Rule where
  start : Fin 6
  stop : Fin 6
  path : List (Fin 6)
deriving DecidableEq

def edge (i j : Fin 6) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨ i=0 ∧ j=5 ∨ i=5 ∧ j=0 ∨
    i=0 ∧ j=2 ∨ i=2 ∧ j=0 ∨ i=3 ∧ j=5 ∨ i=5 ∧ j=3
instance (i j : Fin 6) : Decidable (edge i j) := by unfold edge; infer_instance

private def choices : List (List Rule) := [
[⟨0,0,[0]⟩, ⟨0,1,[0, 1]⟩, ⟨0,2,[0, 2]⟩, ⟨0,5,[0, 5]⟩, ⟨1,0,[1, 0]⟩, ⟨1,1,[1]⟩, ⟨1,2,[1, 2]⟩, ⟨2,0,[2, 0]⟩, ⟨2,1,[2, 1]⟩, ⟨2,2,[2]⟩, ⟨2,3,[2, 3]⟩, ⟨3,2,[3, 2]⟩, ⟨3,3,[3]⟩, ⟨3,4,[3, 4]⟩, ⟨3,5,[3, 5]⟩, ⟨4,3,[4, 3]⟩, ⟨4,4,[4]⟩, ⟨4,5,[4, 5]⟩, ⟨5,0,[5, 0]⟩, ⟨5,3,[5, 3]⟩, ⟨5,4,[5, 4]⟩, ⟨5,5,[5]⟩],
    [⟨0,1,[0, 1]⟩, ⟨0,2,[0, 2]⟩, ⟨0,3,[0, 2, 3]⟩, ⟨0,4,[0, 5, 4]⟩, ⟨0,5,[0, 5]⟩, ⟨1,0,[1, 0]⟩, ⟨1,2,[1, 2]⟩, ⟨1,3,[1, 2, 3]⟩, ⟨1,5,[1, 0, 5]⟩, ⟨2,0,[2, 0]⟩, ⟨2,1,[2, 1]⟩, ⟨2,3,[2, 3]⟩, ⟨2,4,[2, 3, 4]⟩, ⟨2,5,[2, 0, 5]⟩, ⟨3,0,[3, 2, 0]⟩, ⟨3,1,[3, 2, 1]⟩, ⟨3,2,[3, 2]⟩, ⟨3,4,[3, 4]⟩, ⟨3,5,[3, 5]⟩, ⟨4,0,[4, 5, 0]⟩, ⟨4,2,[4, 3, 2]⟩, ⟨4,3,[4, 3]⟩, ⟨4,5,[4, 5]⟩, ⟨5,0,[5, 0]⟩, ⟨5,1,[5, 0, 1]⟩, ⟨5,2,[5, 0, 2]⟩, ⟨5,3,[5, 3]⟩, ⟨5,4,[5, 4]⟩],
    [⟨0,1,[0, 2, 1]⟩, ⟨0,2,[0, 1, 2]⟩, ⟨0,3,[0, 2, 3]⟩, ⟨0,4,[0, 5, 4]⟩, ⟨0,5,[0, 2, 3, 5]⟩, ⟨1,0,[1, 2, 0]⟩, ⟨1,2,[1, 0, 2]⟩, ⟨1,3,[1, 2, 3]⟩, ⟨1,4,[1, 0, 5, 4]⟩, ⟨1,5,[1, 0, 5]⟩, ⟨2,0,[2, 1, 0]⟩, ⟨2,1,[2, 0, 1]⟩, ⟨2,3,[2, 0, 5, 3]⟩, ⟨2,4,[2, 3, 4]⟩, ⟨2,5,[2, 0, 5]⟩, ⟨3,0,[3, 2, 0]⟩, ⟨3,1,[3, 2, 1]⟩, ⟨3,2,[3, 5, 0, 2]⟩, ⟨3,4,[3, 5, 4]⟩, ⟨3,5,[3, 4, 5]⟩, ⟨4,0,[4, 5, 0]⟩, ⟨4,1,[4, 3, 2, 1]⟩, ⟨4,2,[4, 3, 2]⟩, ⟨4,3,[4, 5, 3]⟩, ⟨4,5,[4, 3, 5]⟩, ⟨5,0,[5, 3, 2, 0]⟩, ⟨5,1,[5, 0, 1]⟩, ⟨5,2,[5, 0, 2]⟩, ⟨5,3,[5, 4, 3]⟩, ⟨5,4,[5, 3, 4]⟩],
    [⟨0,1,[0, 5, 3, 2, 1]⟩, ⟨0,2,[0, 5, 3, 2]⟩, ⟨0,3,[0, 1, 2, 3]⟩, ⟨0,4,[0, 2, 3, 4]⟩, ⟨0,5,[0, 2, 3, 5]⟩, ⟨1,0,[1, 2, 3, 5, 0]⟩, ⟨1,2,[1, 0, 5, 3, 2]⟩, ⟨1,3,[1, 0, 2, 3]⟩, ⟨1,4,[1, 0, 5, 4]⟩, ⟨1,5,[1, 2, 0, 5]⟩, ⟨2,0,[2, 3, 5, 0]⟩, ⟨2,1,[2, 3, 5, 0, 1]⟩, ⟨2,3,[2, 0, 5, 3]⟩, ⟨2,4,[2, 0, 5, 4]⟩, ⟨2,5,[2, 1, 0, 5]⟩, ⟨3,0,[3, 2, 1, 0]⟩, ⟨3,1,[3, 2, 0, 1]⟩, ⟨3,2,[3, 5, 0, 2]⟩, ⟨3,4,[3, 2, 0, 5, 4]⟩, ⟨3,5,[3, 2, 0, 5]⟩, ⟨4,0,[4, 3, 2, 0]⟩, ⟨4,1,[4, 3, 2, 1]⟩, ⟨4,2,[4, 5, 0, 2]⟩, ⟨4,3,[4, 5, 0, 2, 3]⟩, ⟨4,5,[4, 3, 2, 0, 5]⟩, ⟨5,0,[5, 3, 2, 0]⟩, ⟨5,1,[5, 0, 2, 1]⟩, ⟨5,2,[5, 0, 1, 2]⟩, ⟨5,3,[5, 0, 2, 3]⟩, ⟨5,4,[5, 0, 2, 3, 4]⟩]]

def rules (gap : Nat) : List Rule := choices[gap-1]?.getD []

def proof (gap : Nat) (R : Rule) : Prop :=
  gap≤R.path.length ∧ R.path.length≤gap+1 ∧ atIndex R.start R.path 0=R.start ∧
  atIndex R.start R.path (R.path.length-1)=R.stop ∧ Chain R.start R.path edge
instance (gap : Nat) (R : Rule) : Decidable (proof gap R) := by unfold proof; infer_instance

private theorem checked (g : Fin 4) : ((rules (g.val+1)).all fun R=>decide (proof (g.val+1) R))=true := by
  fin_cases g <;> decide +kernel

private theorem sound {gap : Nat} (lo : 1≤gap) (hi : gap≤4) {R : Rule} (mem : R∈rules gap) : proof gap R := by
  let g : Fin 4 := ⟨gap-1,by omega⟩
  have eq : g.val+1=gap := by change gap-1+1=gap;omega
  have audit := checked g
  rw [eq] at audit
  exact of_decide_eq_true (List.all_eq_true.mp audit R mem)

abbrev Mask := Fin 64

def hit (m : Mask) (i : Fin 6) : Bool := Nat.testBit m.val i.val

private def weights : List Nat := [0, 1, 1, 2, 2, 3, 3, 4, 2, 3, 3, 4, 4, 5, 5, 6, 1, 2, 2, 3, 3, 4, 4, 5, 3, 4, 4, 5, 5, 6, 6, 7, 1, 2, 2, 3, 3, 4, 4, 5, 3, 4, 4, 5, 5, 6, 6, 7, 2, 3, 3, 4, 4, 5, 5, 6, 4, 5, 5, 6, 6, 7, 7, 8]

def weight (m : Mask) : Nat := weights[m.val]?.getD 0

private theorem weight_correct : ∀ m : Mask,
    weight m=(∑ i : Fin 6,if hit m i then 1 else 0)+(if hit m 2 then 1 else 0)+(if hit m 3 then 1 else 0) := by decide +kernel

private theorem coding : ∀ predicate : Fin 6→Bool,∃ m : Mask,∀ i,hit m i=predicate i := by decide +kernel

private def tables : List (List Nat) := [[0, 39, 7, 39, 15, 47, 15, 47, 60, 63, 63, 63, 63, 63, 63, 63, 56, 63, 63, 63, 63, 63, 63, 63, 60, 63, 63, 63, 63, 63, 63, 63, 57, 63, 63, 63, 63, 63, 63, 63, 61, 63, 63, 63, 63, 63, 63, 63, 57, 63, 63, 63, 63, 63, 63, 63, 61, 63, 63, 63, 63, 63, 63, 63], [0, 62, 45, 63, 59, 63, 63, 63, 55, 63, 63, 63, 63, 63, 63, 63, 45, 63, 45, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 31, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63], [0, 62, 61, 63, 59, 63, 63, 63, 55, 63, 63, 63, 63, 63, 63, 63, 47, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 31, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63], [0, 62, 61, 63, 59, 63, 63, 63, 55, 63, 63, 63, 63, 63, 63, 63, 47, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 31, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63]]

def forbidden (gap : Nat) (a : Mask) : Nat :=
  ((tables[gap-1]?.getD [])[a.val]?).getD 0

private theorem tables_correct (g : Fin 4) : ∀ (a : Mask) (j : Fin 6),
    Nat.testBit (forbidden (g.val+1) a) j.val =
      (rules (g.val+1)).any (fun R=>hit a R.start && decide (R.stop=j)) := by
  fin_cases g <;> decide +kernel

def compatible (gap : Nat) (a b : Mask) : Bool :=
  (forbidden gap a &&& b.val)==0

private theorem compatible_of_no_rule {gap : Nat} (lo : 1≤gap) (hi : gap≤4) (a b : Mask)
    (none : ∀ R∈rules gap,hit a R.start=true → hit b R.stop=true → False) : compatible gap a b=true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and]
  simp only [Nat.zero_testBit]
  by_cases within : n<6
  · apply Bool.eq_false_of_not_eq_true
    intro hits
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hits
    let j : Fin 6 := ⟨n,within⟩
    let g : Fin 4 := ⟨gap-1,by omega⟩
    have eq : g.val+1=gap := by change gap-1+1=gap;omega
    have check := tables_correct g a j
    change Nat.testBit (forbidden (g.val+1) a) n = _ at check
    rw [eq] at check
    rw [check] at left
    obtain ⟨R,listed,paid⟩ := List.any_eq_true.mp left
    obtain ⟨enter,stop⟩ := Bool.and_eq_true_iff.mp paid
    have same : R.stop=j := of_decide_eq_true stop
    have right' : hit b j=true := right
    exact none R listed enter (same ▸ right')
  have peak : 6≤n := by omega
  have h : b.val < 2^n := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) peak)
  simp [Nat.testBit_lt_two_pow h]

private def appendable (xs : List Mask) (m : Mask) : Bool :=
  (List.range xs.length).all fun i=>compatible (xs.length-i) (xs[i]?.getD 0) m

private def extend (collection : List (List Mask)) : List (List Mask) :=
  collection.flatMap fun xs=> ((List.finRange 64).filter (appendable xs)).map fun m=>xs++[m]

private def seeded (first : Mask) : Nat→List (List Mask)
  | 0 => [[first]]
  | n+1 => extend (seeded first n)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem finite_bound (m : Mask) : (seeded m 4).all (fun xs=>decide ((xs.map weight).sum≤8))=true := by
  fin_cases m <;> decide +kernel

private theorem block_mem (f : Nat→Mask)
    (constraints : ∀ i j,i<j → j<5 → compatible (j-i) (f i) (f j)=true) :
    ∀ n,n≤4 → (List.range (n+1)).map f∈seeded (f 0) n := by
  intro n
  induction n with
  | zero => intro _; simp [seeded]
  | succ n ih =>
    intro bound
    have previous := ih (by omega)
    rw [seeded,List.range_succ,List.map_append,List.map_singleton]
    apply List.mem_flatMap.mpr
    refine ⟨(List.range (n+1)).map f,previous,?_⟩
    apply List.mem_map.mpr
    refine ⟨f (n+1),List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,rfl⟩
    apply List.all_eq_true.mpr
    intro i member
    have length : ((List.range (n+1)).map f).length=n+1 := by simp
    have inside : i<n+1 := by rw [length] at member; exact List.mem_range.mp member
    have selected : (((List.range (n+1)).map f)[i]?.getD 0)=f i := by
      rw [getElem?_pos _ i (length.symm ▸ inside)]
      simp
    rw [length] at member ⊢
    rw [selected]
    exact constraints i (n+1) inside (by omega)

theorem window (f : Nat→Mask) (constraints : ∀ i j,i<j → j<5 → compatible (j-i) (f i) (f j)=true) :
    (∑ i∈Finset.range 5,weight (f i))≤8 := by
  have accepted := of_decide_eq_true (List.all_eq_true.mp (finite_bound (f 0)) _ (block_mem f constraints 4 (by decide)))
  rw [List.map_map] at accepted
  have same : (List.range 5).toFinset=Finset.range 5 := by ext i; simp
  rw [←same,List.sum_toFinset _ List.nodup_range]
  exact accepted


private theorem all_windows (m : Nat→Mask)
    (compatible_at : ∀ i j,i<j → j ≤ i+4 → compatible (j-i) (m i) (m j)=true) :
    ∀ k,(∑ i∈Finset.range (5*k),weight (m i))≤8*k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 5*(k+1)=5*k+5 from by omega,Finset.sum_range_add]
    have cellBound := window (fun i=>m (5*k+i)) (by
      intro i j ordered small
      have gap : (5*k+j)-(5*k+i)=j-i := by omega
      have h := compatible_at (5*k+i) (5*k+j) (by omega) (by omega)
      rwa [gap] at h)
    omega

theorem contacts_bound {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (long : 10≤p)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P)
    (wired : ∀ a b,edge a b → G.Adj (Q.vertex a) (Q.vertex b)) :
    (∑ a : Fin 6,PathDoubleSweep.contacts P (Q.vertex a))+
      PathDoubleSweep.contacts P (Q.vertex 2)+PathDoubleSweep.contacts P (Q.vertex 3)≤2*p+5 := by
  classical
  let predicate (k : Nat) (a : Fin 6) : Bool :=
    if h : k<p+1 then decide (G.Adj (Q.vertex a) (P.vertex ⟨k,h⟩)) else false
  let m (k : Nat) : Mask := Classical.choose (coding (predicate k))
  have meaning (k : Nat) (a : Fin 6) : hit (m k) a=predicate k a :=
    Classical.choose_spec (coding (predicate k)) a
  have contact (k : Nat) (a : Fin 6) (h : hit (m k) a=true) :
      ∃ v : Fin (p+1),v.val=k ∧ G.Adj (Q.vertex a) (P.vertex v) := by
    rw [meaning] at h
    dsimp [predicate] at h
    split at h
    · rename_i inside
      exact ⟨⟨k,inside⟩,rfl,of_decide_eq_true h⟩
    · cases h
  have compatible_at (i j : Nat) (ij : i<j) (gap : j ≤ i+4) : compatible (j-i) (m i) (m j)=true := by
    apply compatible_of_no_rule (by omega) (by omega)
    intro R listed enter leave
    obtain ⟨a,ai,hitA⟩ := contact i R.start enter
    obtain ⟨b,bj,hitB⟩ := contact j R.stop leave
    obtain ⟨lower,upper,first,last,chain⟩ := sound (by omega) (by omega) listed
    let r := R.path.length-1
    have size : R.path.length=r+1 := by dsimp [r]; omega
    obtain ⟨D,w⟩ := carrier G Q.vertex Q.injective R.start R.path edge chain wired r size
    have off (k : Fin (p+1)) (l : Fin (r+1)) : P.vertex k≠D.vertex l := by
      rw [w]
      exact apart k _
    have start : G.Adj (P.vertex a) (D.vertex ⟨0,by omega⟩) := by
      rw [w]
      change G.Adj (P.vertex a) (Q.vertex (atIndex R.start R.path 0))
      rw [first]
      exact hitA.symm
    have stop : G.Adj (D.vertex ⟨r,by omega⟩) (P.vertex b) := by
      rw [w]
      change G.Adj (Q.vertex (atIndex R.start R.path (R.path.length-1))) (P.vertex b)
      rw [last]
      exact hitB
    exact standard (bridge_detour P D off a b (by omega)
      (by dsimp [r]; omega) (by dsimp [r]; omega) start stop)
  have whole := all_windows m compatible_at ((p+5)/5)
  have headBound : (∑ i∈Finset.range (p+1),weight (m i))≤2*p+5 := by
    have room : p+1≤5*((p+5)/5) := by omega
    have headLe : (∑ i∈Finset.range (p+1),weight (m i))≤
        ∑ i∈Finset.range (5*((p+5)/5)),weight (m i) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono room)
    omega
  let cell (a : Fin 6) (i : Fin (p+1)) : Nat := if G.Adj (Q.vertex a) (P.vertex i) then 1 else 0
  have row (a : Fin 6) : PathDoubleSweep.contacts P (Q.vertex a)=∑ i,cell a i := by
    unfold PathDoubleSweep.contacts
    rw [Fintype.card_subtype]
    change ({i : Fin (p+1) | G.Adj (Q.vertex a) (P.vertex i)} : Finset _).card=_
    calc
      _ = (∑ i∈(Finset.univ.filter (fun i : Fin (p+1)=>G.Adj (Q.vertex a) (P.vertex i))),1) := by simp
      _ = _ := Finset.sum_filter _ _
  have col (i : Fin (p+1)) (a : Fin 6) : (if hit (m i.val) a then 1 else 0)=cell a i := by
    simp only [meaning,predicate,dif_pos i.isLt,decide_eq_true_eq]
    rfl
  have eq : (∑ a : Fin 6,PathDoubleSweep.contacts P (Q.vertex a))+
      PathDoubleSweep.contacts P (Q.vertex 2)+PathDoubleSweep.contacts P (Q.vertex 3)=
      ∑ i : Fin (p+1),weight (m i.val) := by
    simp only [row]
    rw [Finset.sum_comm]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [weight_correct]
    simp only [col]
  rw [eq,Fin.sum_univ_eq_sum_range (fun i=>weight (m i))]
  exact headBound

#print axioms contacts_bound

end Erdos556External.Odd29FiveContactBlock
