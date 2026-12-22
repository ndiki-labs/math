module
import all Erdos556External.SeparatorGeometry
import all Erdos556External.PathSegmentSplice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-! Christian Hissibini. The smallest permitted rooted path cannot
have a central segment with these three actual degree/size bounds. -/
namespace Erdos556External.RootedCentralShortcut

open SimpleGraph SeparatorGeometry
set_option autoImplicit false
universe u

/-- A shortest path among those of length at least ℓ, with a central
segment of h edges and both tails at most h, violates the degree sum. -/
theorem impossible {V : Type u} [Fintype V] (G : SimpleGraph V) {x y : V}
    {p ℓ h r δ : Nat} (P : ComponentPath G p x y)
    (minimal : ∀ q,ℓ≤q → Nonempty (ComponentPath G q x y) → p≤q)
    (depth : 3≤h) (leftTail : r≤h) (central : r+h≤p) (rightTail : p≤r+2*h)
    (surplus : ℓ+h≤p+1) (room : h+1≤p)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (dense : Fintype.card V+3<2*δ+h) : False := by
  classical
  let Q := P.path
  let i : Fin (p+1) := ⟨r,by omega⟩
  let j : Fin (p+1) := ⟨r+h,by omega⟩
  let v := Q.vertex i
  let w := Q.vertex j
  have noChord (a b : Fin (p+1)) (gap : a.val+2≤b.val) (short : b.val≤a.val+h) :
      ¬G.Adj (Q.vertex a) (Q.vertex b) := by
    intro chord
    have distinct : Q.vertex a≠Q.vertex b := chord.ne
    let edgePath : Erdos556.OddWindows.Path G.Adj (1+1) :=
      { vertex := fun t => if t.val=0 then Q.vertex a else Q.vertex b
        injective := by
          intro x y same
          fin_cases x <;> fin_cases y <;> simp_all
        step := by
          intro index
          fin_cases index
          simpa using chord }
    obtain ⟨path,first,last,_⟩ :=
      PathSegmentSplice.replace_segment Q edgePath (by omega) a b (by omega)
        (by simp [edgePath]) (by simp [edgePath]) (by intro t positive small;omega)
    have bounded := minimal (p-b.val+a.val+1) (by have := b.isLt;omega)
      ⟨⟨path,first.trans P.starts,last.trans P.ends⟩⟩
    have := b.isLt
    omega
  have shared_on_path {z : V} (L : G.Adj v z) (R : G.Adj w z) : ∃ k,Q.vertex k=z := by
    by_contra! fresh
    obtain ⟨q,length,_,shorter,path,first,last,_⟩ :=
      PathSegmentSplice.fresh_shortcut Q i j (by dsimp only [i,j];omega)
        (by dsimp only [i,j];omega) z fresh L R.symm
    have bounded := minimal q (by dsimp only [i,j] at length;omega)
      ⟨⟨path,first.trans P.starts,last.trans P.ends⟩⟩
    omega
  have leftCentral (a : Fin (p+1)) (begins : r≤a.val) (ends : a.val≤r+h)
      (edge : G.Adj v (Q.vertex a)) : a.val=r+1 := by
    by_cases atStart : a.val=r
    · have same : a=i := Fin.ext atStart
      exact False.elim (G.irrefl (by simpa only [same,v] using edge))
    by_contra notNext
    exact noChord i a (by dsimp only [i];omega) (by dsimp only [i];omega) edge
  have rightCentral (a : Fin (p+1)) (begins : r≤a.val) (ends : a.val≤r+h)
      (edge : G.Adj w (Q.vertex a)) : a.val+1=r+h := by
    by_cases atEnd : a.val=r+h
    · have same : a=j := Fin.ext atEnd
      exact False.elim (G.irrefl (by simpa only [same,w] using edge))
    by_contra notPrevious
    exact noChord a j (by dsimp only [j];omega) (by dsimp only [j];omega) edge.symm
  have shared_at_border (a : Fin (p+1)) (L : G.Adj v (Q.vertex a)) (R : G.Adj w (Q.vertex a)) :
      a.val+1=r ∨ a.val=r+h+1 := by
    by_cases before : a.val<r
    · left
      by_contra! notPrevious
      exact noChord a i (by dsimp only [i];omega) (by dsimp only [i];omega) L.symm
    by_cases after : r+h<a.val
    · right
      by_contra! notNext
      exact noChord j a (by dsimp only [j];omega) (by dsimp only [j];have := a.isLt;omega) R
    have left := leftCentral a (by omega) (by omega) L
    have right := rightCentral a (by omega) (by omega) R
    omega
  let L := G.neighborFinset v
  let R := G.neighborFinset w
  let earlier := Q.vertex ⟨r-1,by omega⟩
  let later := Q.vertex ⟨min p (r+h+1),by omega⟩
  have overlap : L∩R ⊆ {earlier,later} := by
    intro z member
    have adjL : G.Adj v z := (G.mem_neighborFinset v z).1 (Finset.mem_inter.1 member).1
    have adjR : G.Adj w z := (G.mem_neighborFinset w z).1 (Finset.mem_inter.1 member).2
    obtain ⟨a,rfl⟩ := shared_on_path adjL adjR
    rcases shared_at_border a adjL adjR with atBefore | atAfter
    · have equal : a=(⟨r-1,by omega⟩ : Fin (p+1)) := Fin.ext (by change a.val=r-1;omega)
      simp [earlier,equal]
    · have equal : a=(⟨min p (r+h+1),by omega⟩ : Fin (p+1)) := Fin.ext (by change a.val=min p (r+h+1);have := a.isLt;omega)
      simp [later,equal]
  have atMostTwo : (L∩R).card≤2 :=
    (Finset.card_le_card overlap).trans Finset.card_le_two
  let interval := Finset.Icc r (r+h)
  let indices := (interval.erase (r+1)).erase (r+h-1)
  have inFirst : r+1∈interval := Finset.mem_Icc.2 ⟨by omega,by omega⟩
  have inSecond : r+h-1∈interval.erase (r+1) :=
    Finset.mem_erase.2 ⟨by omega,Finset.mem_Icc.2 ⟨by omega,by omega⟩⟩
  have fullCount : interval.card=h+1 := by
    change (Finset.Icc r (r+h)).card=h+1
    rw [Nat.card_Icc]
    omega
  have indexCount : indices.card=h-1 := by
    dsimp only [indices]
    rw [Finset.card_erase_of_mem inSecond,Finset.card_erase_of_mem inFirst,fullCount]
    omega
  have position (a : ↥indices) : r≤a.val ∧ a.val≤r+h :=
    Finset.mem_Icc.1 (Finset.mem_erase.1 (Finset.mem_erase.1 a.property).2).2
  let embed : ↥indices ↪ V :=
    ⟨fun a => Q.vertex ⟨a.val,by have := (position a).2;omega⟩,
      fun a b equal => Subtype.ext (congrArg Fin.val (Q.injective equal))⟩
  let holes := indices.attach.map embed
  have holesCount : holes.card=h-1 := by simpa only [holes,Finset.card_map,Finset.card_attach] using indexCount
  have separate : Disjoint holes (L∪R) := by
    apply Finset.disjoint_left.2
    intro z inHoles inUnion
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.1 inHoles
    let a' : Fin (p+1) := ⟨a.val,by have := (position a).2;omega⟩
    have notLeft : a.val≠r+1 := (Finset.mem_erase.1 (Finset.mem_erase.1 a.property).2).1
    have notRight : a.val≠r+h-1 := (Finset.mem_erase.1 a.property).1
    rcases Finset.mem_union.1 inUnion with left | right
    · exact notLeft (leftCentral a' (position a).1 (position a).2 ((G.mem_neighborFinset v _).1 left))
    · have hit := rightCentral a' (position a).1 (position a).2 ((G.mem_neighborFinset w _).1 right)
      exact notRight (by dsimp only [a'] at hit;omega)
  have count := Finset.card_le_univ (holes∪(L∪R))
  rw [Finset.card_union_of_disjoint separate,holesCount] at count
  have balance := Finset.card_union_add_card_inter L R
  have left : δ≤L.card := by
    rw [show L.card=G.degree v from G.card_neighborFinset_eq_degree v,←card_neighborSet_eq_degree]
    have same : TwoPathExtension.degree G.Adj v=Fintype.card ↥(G.neighborSet v) :=
      Fintype.card_congr (Equiv.refl _)
    exact le_trans (minimum v) same.le
  have right : δ≤R.card := by
    rw [show R.card=G.degree w from G.card_neighborFinset_eq_degree w,←card_neighborSet_eq_degree]
    have same : TwoPathExtension.degree G.Adj w=Fintype.card ↥(G.neighborSet w) :=
      Fintype.card_congr (Equiv.refl _)
    exact le_trans (minimum w) same.le
  omega

#check impossible
#print axioms impossible

end Erdos556External.RootedCentralShortcut
