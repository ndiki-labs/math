module
import all ShortSeparatedFan

namespace Erdos556External.ShortAssignedBridge
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
universe u
set_option autoImplicit false

theorem find {V : Type u} [Fintype V] (G : SimpleGraph V) (connected : G.Preconnected)
    {D : Nat} (minimum : ∀ v,D≤degree G.Adj v)
    (L R : V→Prop) (left : ∃ a,L a) (right : ∃ b,R b)
    (room : Nat.card {v // ¬L v ∧ ¬R v}<2*D) :
    ∃ a b, L a ∧ R b ∧ ∃ W : G.Walk a b,W.length≤6 := by
  classical
  let possible (n : Nat) := ∃ a b,L a ∧ R b ∧ G.dist a b=n
  have candidate : ∃ n,possible n := by
    obtain ⟨a,ha⟩ := left
    obtain ⟨b,hb⟩ := right
    exact ⟨_,a,b,ha,hb,rfl⟩
  let sep := Nat.find candidate
  obtain ⟨a,b,ha,hb,same⟩ := Nat.find_spec candidate
  change G.dist a b=sep at same
  have minimal (x y : V) (hx : L x) (hy : R y) : sep≤G.dist x y :=
    Nat.find_min' candidate ⟨x,y,hx,hy,rfl⟩
  obtain ⟨W,hW⟩ := (connected a b).exists_walk_length_eq_dist
  by_cases short : W.length≤6
  · exact ⟨a,b,ha,hb,W,short⟩
  have avoids (k : Nat) (early : 2≤k) (late : k+2≤W.length)
      (v : V) (edge : G.Adj (W.getVert k) v) : ¬L v ∧ ¬R v := by
    constructor
    · intro h
      have shorter := G.dist_le (Walk.cons edge.symm (W.drop k))
      rw [Walk.length_cons, Walk.drop_length] at shorter
      have pay := minimal v b h hb
      omega
    intro h
    have shorter := G.dist_le ((W.take k).append (Walk.cons edge Walk.nil))
    rw [Walk.length_append, Walk.take_length, Walk.length_cons, Walk.length_nil,
      Nat.min_eq_left (by omega : k≤W.length)] at shorter
    have pay := minimal a v ha h
    omega
  let z := W.getVert 2
  let w := W.getVert (W.length-2)
  have far : 3≤G.dist z w := by
    have first := ShortSeparatedFan.on_geodesic W hW 2 (by omega)
    have last := ShortSeparatedFan.on_geodesic W hW (W.length-2) (by omega)
    have triangle := ShortOutsidePacking.triangle (connected a z) (connected z w)
    change G.dist a w≤G.dist a z+G.dist z w at triangle
    change G.dist a z=2 at first
    change G.dist a w=W.length-2 at last
    omega
  let Z := {v : V // G.Adj z v}
  let B := {v : V // G.Adj w v}
  let M := {v : V // ¬L v ∧ ¬R v}
  let send : Z ⊕ B → M :=
    Sum.elim (fun v=>⟨v.val,avoids 2 (by decide) (by omega) v.val v.property⟩)
      (fun v=>⟨v.val,avoids (W.length-2) (by omega) (by omega) v.val v.property⟩)
  have disjoint (v : V) (leftEdge : G.Adj z v) (rightEdge : G.Adj w v) : False := by
    have short := G.dist_le (Walk.cons leftEdge (Walk.cons rightEdge.symm Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at short
    omega
  have one : Function.Injective send := by
    rintro (u|u) (v|v) same
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : M=>t.val) same))
    · have eq : u.val=v.val := congrArg (fun t : M=>t.val) same
      exact (disjoint u.val u.property (eq ▸ v.property)).elim
    · have eq : u.val=v.val := congrArg (fun t : M=>t.val) same
      exact (disjoint v.val v.property (eq ▸ u.property)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : M=>t.val) same))
  have volume := Fintype.card_le_of_injective send one
  rw [Fintype.card_sum] at volume
  have left := minimum z
  have right := minimum w
  change D≤Fintype.card Z at left
  change D≤Fintype.card B at right
  change Nat.card M<2*D at room
  rw [Nat.card_eq_fintype_card] at room
  omega

#print axioms find
end Erdos556External.ShortAssignedBridge
