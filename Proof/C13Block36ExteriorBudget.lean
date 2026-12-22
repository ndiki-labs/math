module
import all C13ColourReductionAfter37

/-! Christian Hissibini, private. Recruit the near-complete exterior
twelve-vertex block from the actual dense blue decomposition. -/
namespace Erdos556External.C13Block36ExteriorBudget

open RamseyC9 ExteriorBlockReduction
open C13BipartiteDefects (side size_sum oriented)
set_option autoImplicit false

private def shortCap (s : Nat) : Nat :=
  if s≤12 then s.choose 2
  else max (s*s/4) (max (15+6*(s-6)) (55+2*(s-12+1)))

private theorem short_bound (s : Nat) (size : s≤14) (G : Graph s)
    (connected : s=2 ∨ G.IsTwoConnected) (avoid : ¬ContainsExact G 13) : G.edgeCount≤shortCap s := by
  by_cases tiny : s≤12
  · rw [shortCap,ite_eq_left tiny]
    have bound : G.edgeCount≤(edgePairs s).length := List.countP_le_length
    have count : ∀ x : Fin 13,(edgePairs x.val).length=x.val.choose 2 := by decide +kernel
    exact (count ⟨s,by omega⟩) ▸ bound
  by_contra! many
  rw [shortCap,ite_eq_right tiny] at many
  have sq : s*s<4*G.edgeCount := by omega
  have noLong : ¬G.HasCycleAtLeast 13 := fun cyc=>
    avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G sq 13 (by decide) cyc)
  have cap := KopylovOdd.kopylov_odd (m:=6) G (by decide) (by omega)
    (connected.resolve_left (by omega)) noLong
  have eq : 2*s-22=2*(s-12+1) := by omega
  simp only [show (6 : Nat).choose 2=15 by decide,show (11 : Nat).choose 2=55 by decide] at cap
  omega

private def withoutTwelve (t : Nat) : Nat :=
  ([0,1,3,6,10,15,21,28,36,45,55,56,59,63] : List Nat)[t]?.getD 0

private theorem budget_step : ∀ (t i : Fin 14), (1 ≤ i.val) → (i.val ≤ t.val) → (i.val ≠ 11) →
    shortCap (i.val+1)+withoutTwelve (t.val-i.val)≤withoutTwelve t.val := by
  decide +kernel

private theorem budget_mono : ∀ t : Fin 14,withoutTwelve t.val≤63 := by decide +kernel

private theorem smallPacking {α : Type} (blocks : List α) (cost value : α→Nat)
    (budget : (blocks.map cost).sum≤13)
    (data : ∀ b∈blocks,1≤cost b ∧ cost b≠11 ∧ value b≤shortCap (cost b+1)) :
    (blocks.map value).sum≤withoutTwelve (blocks.map cost).sum := by
  induction blocks with
  | nil => exact Nat.zero_le _
  | cons b rest ih =>
    have fit : cost b+(rest.map cost).sum≤13 := budget
    obtain ⟨positive,width,cap⟩ := data b (List.mem_cons_self ..)
    have tail := ih (by omega) (fun x hx=>data x (List.mem_cons_of_mem b hx))
    let t : Fin 14 := ⟨cost b+(rest.map cost).sum,by omega⟩
    let i : Fin 14 := ⟨cost b,by omega⟩
    have step := budget_step t i positive (by dsimp [t,i];omega) width
    have dif : t.val-i.val=(rest.map cost).sum := by dsimp [t,i];omega
    rw [dif] at step
    exact (Nat.add_le_add cap tail).trans step

theorem profile (B : Graph 36) (dense : 323≤B.edgeCount)
    (part : Fin 36→Bool) (proper : ∀ i j,B.Adj i j → part i≠part j) :
    B.edgeCount≤324 ∧
      ((side part false).card=17 ∧ (side part true).card=19 ∨
       (side part false).card=18 ∧ (side part true).card=18 ∨
       (side part false).card=19 ∧ (side part true).card=17) := by
  have bound := oriented B part proper false
  have total := size_sum part false
  simp only [Bool.not_false] at bound total
  have fits : ∀ x : Fin 37,x.val*(36-x.val)≤324 ∧
      (323≤x.val*(36-x.val) → x.val=17 ∨ x.val=18 ∨ x.val=19) := by decide +kernel
  have cap := fits ⟨(side part false).card,by omega⟩
  have rhs : (side part true).card=36-(side part false).card := by omega
  change (side part false).card*(36-(side part false).card)≤324 ∧
    (323≤(side part false).card*(36-(side part false).card) → _) at cap
  rw [←rhs] at cap
  refine ⟨by omega,?_⟩
  rcases cap.2 (by omega) with h|h|h
  · change (side part false).card=17 at h
    exact Or.inl ⟨h,by rw [rhs,h]⟩
  · change (side part false).card=18 at h
    exact Or.inr (Or.inl ⟨h,by rw [rhs,h]⟩)
  change (side part false).card=19 at h
  exact Or.inr (Or.inr ⟨h,by rw [rhs,h]⟩)

theorem recruit (G : Graph 49) (D : G.BlockDecomposition) (dense : 392≤G.edgeCount)
    (avoid : ¬ContainsExact G 13) (B : VertexSubset 49) (memB : B∈D.blocks)
    (order : B.order=36) (capB : (G.induced B.vertex).edgeCount≤324) :
    ∃ C ∈ D.blocks,C.order=12 ∧ 65≤(G.induced C.vertex).edgeCount := by
  classical
  let cost (b : VertexSubset 49) := b.order-1
  let value (b : VertexSubset 49) := (G.induced b.vertex).edgeCount
  let tail := D.blocks.erase B
  have edgeTot : (D.blocks.map value).sum=G.edgeCount := D.edge_sum.symm
  have budgetTot : (D.blocks.map cost).sum≤48 := D.vertex_budget
  have same : (B::tail).Perm D.blocks := (List.perm_cons_erase memB).symm
  have edgeSame := (same.map value).sum_eq
  have costSame := (same.map cost).sum_eq
  simp only [List.map_cons,List.sum_cons] at edgeSame costSame
  have bCost : cost B=35 := by simp [cost,order]
  have tailCost : (tail.map cost).sum≤13 := by omega
  have tailEdge : 68≤(tail.map value).sum := by
    change 392≤G.edgeCount at dense
    change value B≤324 at capB
    omega
  have bFacts (b : VertexSubset 49) (hb : b∈D.blocks) :
      1≤cost b ∧ b.order=cost b+1 := by have := D.order_ge_two b hb;dsimp [cost];omega
  have positive (bs : List (VertexSubset 49)) (b : VertexSubset 49) (hb : b∈bs) :
      cost b≤(bs.map cost).sum := List.le_sum_of_mem (List.mem_map_of_mem hb)
  have capLocal (b : VertexSubset 49) (hb : b∈D.blocks) (small : b.order≤14) :
      value b≤shortCap b.order :=
    short_bound b.order small _ (D.connected b hb)
      (fun h=>avoid (exact_cycle_of_induced G b.vertex b.injective h))
  have exists12 : ∃ C∈tail,C.order=12 := by
    by_contra! absent
    have pack := smallPacking tail cost value tailCost (fun c hc=>by
      have member := List.mem_of_mem_erase hc
      obtain ⟨pos,precise⟩ := bFacts c member
      have budget := positive tail c hc
      refine ⟨pos,fun eq=>absent c hc (by omega),?_⟩
      rw [←precise]
      exact capLocal c member (by omega))
    have upper := budget_mono ⟨(tail.map cost).sum,by omega⟩
    change withoutTwelve (tail.map cost).sum≤63 at upper
    omega
  obtain ⟨C,memC,cOrder⟩ := exists12
  let last := tail.erase C
  have cSame : (C::last).Perm tail := (List.perm_cons_erase memC).symm
  have leftoverC := (cSame.map cost).sum_eq
  have leftoverE := (cSame.map value).sum_eq
  simp only [List.map_cons,List.sum_cons] at leftoverC leftoverE
  have cCost : cost C=11 := by simp [cost,cOrder]
  have lastFit : (last.map cost).sum≤2 := by omega
  have lastEdges := smallPacking last cost value (lastFit.trans (by decide)) (fun c hc=>by
    have member := List.mem_of_mem_erase (List.mem_of_mem_erase hc)
    obtain ⟨pos,precise⟩ := bFacts c member
    have budget := positive last c hc
    refine ⟨pos,by omega,?_⟩
    rw [←precise]
    exact capLocal c member (by omega))
  have small : ∀ t : Fin 3,withoutTwelve t.val≤3 := by decide +kernel
  have upper := small ⟨(last.map cost).sum,by omega⟩
  change withoutTwelve (last.map cost).sum≤3 at upper
  exact ⟨C,List.mem_of_mem_erase memC,cOrder,by change 65≤value C;omega⟩

#print axioms profile
#print axioms recruit
end Erdos556External.C13Block36ExteriorBudget
