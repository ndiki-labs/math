module
import all Erdos556External.ExteriorBlockReduction
import Mathlib.Data.Nat.Choose.Basic

/-! Christian Hissibini, private. Recruit an actual dense block in the
C13 reduction. The only scientific premise here is the stated local
exact odd-cycle edge ceiling; the block partition and budget are checked. -/
namespace Erdos556External.C13BlockBudget

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def oddCap (s : Nat) : Nat :=
  if s≤12 then Nat.choose s 2 else if s≤21 then 66+Nat.choose (s-11) 2 else s*s/4

def table35 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 67, 69, 72, 76, 81, 87, 94, 102, 111, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 307, 309, 312, 316, 321, 327, 334, 342, 351, 361, 372, 373, 375, 378]
def table49 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 67, 69, 72, 76, 81, 87, 94, 102, 111, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600]

def allowance (M t : Nat) : Nat :=
  (if M=35 then table35 else table49)[t]?.getD 0

private theorem step35 : ∀ t i : Fin 49,1≤i.val → i.val≤t.val → i.val+1≤35 →
    oddCap (i.val+1)+allowance 35 (t.val-i.val)≤allowance 35 t.val := by decide +kernel

private theorem step49 : ∀ t i : Fin 49,1≤i.val → i.val≤t.val → i.val+1≤49 →
    oddCap (i.val+1)+allowance 49 (t.val-i.val)≤allowance 49 t.val := by decide +kernel

private theorem monotone35 : ∀ a b : Fin 49,a.val≤b.val → allowance 35 a.val≤allowance 35 b.val := by
  decide +kernel

private theorem monotone49 : ∀ a b : Fin 49,a.val≤b.val → allowance 49 a.val≤allowance 49 b.val := by
  decide +kernel

private theorem packing {α : Type} (M : Nat) (chosen : M=35 ∨ M=49)
    (L : List α) (cost value : α→Nat)
    (fits : (L.map cost).sum≤48)
    (levels : ∀ x∈L,1≤cost x ∧ cost x+1≤M ∧ value x≤oddCap (cost x+1)) :
    (L.map value).sum≤allowance M (L.map cost).sum := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ⟨nonzero,width,direct⟩ := levels a (by simp)
    have used : cost a+(rest.map cost).sum≤48 := by simpa using fits
    have other := ih (by omega) (fun x hx=>levels x (List.mem_cons_of_mem a hx))
    let t : Fin 49 := ⟨cost a+(rest.map cost).sum,by omega⟩
    let i : Fin 49 := ⟨cost a,by omega⟩
    have step : oddCap (cost a+1)+allowance M (rest.map cost).sum≤
        allowance M (cost a+(rest.map cost).sum) := by
      have check : oddCap (i.val+1)+allowance M (t.val-i.val)≤allowance M t.val := by
        rcases chosen with rfl | rfl
        · exact step35 t i nonzero (by dsimp [t,i];omega) width
        exact step49 t i nonzero (by dsimp [t,i];omega) width
      have difference : t.val-i.val=(rest.map cost).sum := by dsimp [t,i];omega
      rwa [difference] at check
    exact Nat.le_trans (Nat.add_le_add direct other) step

private theorem full35 : allowance 35 48=378 := by decide +kernel

def target (b : Nat) : Nat :=
  ([323,325,326,337,347,356,364,371,377,382,386,389,391,392] : List Nat)[b-36]?.getD 0

private theorem targets : ∀ b : Fin 50,36≤b.val →
    392-allowance 49 (49-b.val)=target b.val := by decide +kernel

private theorem sum_perm {a b : List Nat} (permutation : a.Perm b) : a.sum=b.sum := by
  induction permutation with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap x y rest => simp only [List.sum_cons,Nat.add_left_comm]
  | trans _ _ first second => exact first.trans second

theorem recruit (G : Graph 49) (dense : 392≤G.edgeCount) (avoid : ¬ContainsExact G 13)
    (localBound : ∀ s≤49,∀ H : Graph s,H.IsTwoConnected →
      ¬ContainsExact H 13 → H.edgeCount≤oddCap s) :
    ∃ B : VertexSubset 49,36≤B.order ∧ (G.induced B.vertex).IsTwoConnected ∧
      ¬ContainsExact (G.induced B.vertex) 13 ∧ target B.order≤(G.induced B.vertex).edgeCount := by
  classical
  obtain ⟨decomposition⟩ := G.exists_blockDecomposition
  let cost (B : VertexSubset 49) := B.order-1
  let value (B : VertexSubset 49) := (G.induced B.vertex).edgeCount
  let blocks := decomposition.blocks
  have noLocal (B : VertexSubset 49) : ¬ContainsExact (G.induced B.vertex) 13 :=
    fun cycle=>avoid (exact_cycle_of_induced G B.vertex B.injective cycle)
  have values (B : VertexSubset 49) (member : B∈blocks) : value B≤oddCap B.order := by
    rcases decomposition.connected B member with two | connected
    · have crossed := (G.induced B.vertex).edge_count_le_small_bound (by omega)
      rw [show cycleFreeEdgeBound B.order=1 by rw [two];rfl] at crossed
      have over : oddCap B.order=1 := by rw [two];decide
      exact over.symm ▸ crossed
    exact localBound B.order B.order_le _ connected (noLocal B)
  have costBounds (B : VertexSubset 49) (member : B∈blocks) : 1≤cost B := by
    have h := decomposition.order_ge_two B member
    dsimp [cost]
    omega
  have precise (B : VertexSubset 49) (member : B∈blocks) : cost B+1=B.order := by
    have h := decomposition.order_ge_two B member
    dsimp [cost];omega
  have whole : (blocks.map value).sum=G.edgeCount := decomposition.edge_sum.symm
  have room : (blocks.map cost).sum≤48 := decomposition.vertex_budget
  have existsBig : ∃ B∈blocks,36≤B.order := by
    by_cases has : ∃ B∈blocks,36≤B.order
    · exact has
    exfalso
    have packed := packing 35 (Or.inl rfl) blocks cost value room (fun B member=>by
      have h : ¬36≤B.order := fun enough=>has ⟨B,member,enough⟩
      rw [precise B member]
      exact ⟨costBounds B member,by omega,values B member⟩)
    rw [whole] at packed
    have limit := monotone35 ⟨(blocks.map cost).sum,by omega⟩ ⟨48,by decide⟩ room
    change allowance 35 (blocks.map cost).sum≤allowance 35 48 at limit
    rw [full35] at limit
    omega
  obtain ⟨B,member,large⟩ := existsBig
  let other := blocks.erase B
  have apart : (B::other).Perm blocks := (List.perm_cons_erase member).symm
  have costSum := sum_perm (apart.map cost)
  have valueSum := sum_perm (apart.map value)
  simp only [List.map_cons,List.sum_cons] at costSum valueSum
  have otherRoom : (other.map cost).sum≤49-B.order := by
    have booked := precise B member
    omega
  have leftBound := packing 49 (Or.inr rfl) other cost value (by omega) (fun C memberC=>by
    have actual := List.mem_of_mem_erase memberC
    rw [precise C actual]
    exact ⟨costBounds C actual,C.order_le,values C actual⟩)
  have bUpper := B.order_le
  have numeric := monotone49 ⟨(other.map cost).sum,by omega⟩ ⟨49-B.order,by omega⟩ otherRoom
  change allowance 49 (other.map cost).sum≤allowance 49 (49-B.order) at numeric
  have exterior := Nat.le_trans leftBound numeric
  have exactly := targets ⟨B.order,by omega⟩ large
  change 392-allowance 49 (49-B.order)=target B.order at exactly
  have connected := (decomposition.connected B member).resolve_left (by omega)
  exact ⟨B,large,connected,noLocal B,by change target B.order≤value B;omega⟩

#print axioms recruit

end Erdos556External.C13BlockBudget
