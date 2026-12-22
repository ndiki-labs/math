module
import all C8TriplePressure

/-! Christian Hissibini, private. One-colour bipartite caps with no
minimum degree assumption, for the orders arising after odd-cycle deletion. -/
namespace Erdos556External.C8BipartiteCaps
open RamseyC9 ExteriorBlockReduction C8BipartiteTriples C8TriplePressure
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def cap (n : Nat) : Nat :=
  ([0,0,1,2,4,6,9,12,15,18,21,25,30,33,38,42,48,52,58,63,70,76,83,90,100] : List Nat)[n]?.getD 0

private def certified (l b h : Nat) : Prop :=
  pressure l b h ∧ ∀ a : Fin 25,4≤a.val → a.val≤b → C8RectangleCap.bound b l a.val<h

private instance (l b h : Nat) : Decidable (certified l b h) := by
  unfold certified
  infer_instance

private theorem side_pressure {l b : Nat} (room : l+b≤24) (possible : cap (l+b)+1≤l*b) :
    certified l b (cap (l+b)+1) ∨ certified b l (cap (l+b)+1) := by
  have checked : ∀ l b : Fin 25,l.val+b.val≤24 → cap (l.val+b.val)+1≤l.val*b.val →
      certified l.val b.val (cap (l.val+b.val)+1) ∨ certified b.val l.val (cap (l.val+b.val)+1) :=
    by decide +kernel
  exact checked ⟨l,by omega⟩ ⟨b,by omega⟩ room possible

private theorem forbid {n threshold : Nat} (G : Graph n) (L R : Finset (Fin n))
    (upper : n≤24) (apart : Disjoint L R) (cover : L∪R=Finset.univ)
    (left : ∀ x∈L,∀ y∈L,¬G.Adj x y) (right : ∀ x∈R,∀ y∈R,¬G.Adj x y)
    (dense : threshold≤G.edgeCount) (possible : threshold≤L.card*R.card)
    (chosen : certified L.card R.card threshold) (absent : ¬ContainsExact G 8) : False := by
  have rows := edge_payment G L R apart cover left right
  obtain ⟨T,inT,three,wide⟩ :=
    exists_common G L R (by omega : n≤29) rows dense possible chosen.1
  have upperBound := C8RectangleCap.edge_bound G R L T apart.symm
    ((Finset.union_comm _ _).trans cover) right left inT three wide absent
  have aCap : (common G R T).card≤R.card := Finset.card_le_card (Finset.filter_subset _ _)
  have aRoom : (common G R T).card<25 := aCap.trans_lt
    ((Finset.card_le_univ R).trans_lt (by simpa using (show n<25 by omega)))
  have contradiction := chosen.2 ⟨(common G R T).card,aRoom⟩ wide aCap
  change C8RectangleCap.bound R.card L.card (common G R T).card<threshold at contradiction
  omega

theorem bipartite_cap {n : Nat} (G : Graph n) (upper : n≤24)
    (bipartite : C8BipartiteClosure.Bipartite G) (absent : ¬ContainsExact G 8) :
    G.edgeCount≤cap n := by
  classical
  by_contra! rich
  obtain ⟨part,compatible⟩ := bipartite
  let L := (Finset.univ : Finset (Fin n)).filter (fun x=>part x=false)
  let R := (Finset.univ : Finset (Fin n)).filter (fun x=>part x=true)
  have apart : Disjoint L R := Finset.disjoint_left.mpr (fun _ left right=>
    Bool.false_ne_true ((Finset.mem_filter.mp left).2.symm.trans (Finset.mem_filter.mp right).2))
  have cover : L∪R=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    cases h : part x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have size : L.card+R.card=n := by
    rw [←Finset.card_union_of_disjoint apart,cover,Finset.card_univ,Fintype.card_fin]
  have left (x : Fin n) (hx : x∈L) (y : Fin n) (hy : y∈L) (e : G.Adj x y) : False :=
    compatible x y e ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have right (x : Fin n) (hx : x∈R) (y : Fin n) (hy : y∈R) (e : G.Adj x y) : False :=
    compatible x y e ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have rows := edge_payment G L R apart cover left right
  have capEdges : G.edgeCount≤L.card*R.card := by
    rw [rows,Nat.mul_comm L.card R.card]
    have per (y : Fin n) (_ : y∈R) : (neighbors G L y).card≤L.card :=
      Finset.card_le_card (fun _ hit=>(Finset.mem_filter.mp hit).1)
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s:=R) (g:=fun _=>L.card) per
  have room : cap (L.card+R.card)+1≤L.card*R.card := by rw [size];omega
  have choices := side_pressure (l:=L.card) (b:=R.card) (by omega) room
  rw [size] at choices room
  rcases choices with chosen|chosen
  · exact forbid G L R upper apart cover left right (by omega : cap n+1≤G.edgeCount)
      room chosen absent
  exact forbid G R L upper apart.symm ((Finset.union_comm _ _).trans cover) right left
    (by omega : cap n+1≤G.edgeCount) (by simpa only [Nat.mul_comm R.card L.card] using room)
    chosen absent

#print axioms bipartite_cap
end Erdos556External.C8BipartiteCaps
