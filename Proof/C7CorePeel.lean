module
import all C7HighDegree
namespace Erdos556External.C7CorePeel
open RamseyC9 ExteriorBlockReduction
open C7OrderFourteenMinimum (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

private def removal {n : Nat} (v : Fin (n+1)) := (Finset.univ : Finset (Fin (n+1))).erase v

private theorem removalSize {n : Nat} (v : Fin (n+1)) : (removal v).card=n := by
  simp [removal,Finset.card_erase_of_mem]

private noncomputable def retained {n : Nat} (v : Fin (n+1)) : Fin n ↪ Fin (n+1) :=
  (Finset.equivFinOfCardEq (removalSize v)).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

private theorem range_retained {n : Nat} (v w : Fin (n+1)) : w∈Set.range (retained v) ↔ w≠v := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (Finset.mem_erase.mp ((Finset.equivFinOfCardEq (removalSize v)).symm i).property).1
  intro ne
  let W : removal v := ⟨w,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  exact ⟨(Finset.equivFinOfCardEq (removalSize v)) W,
    congrArg Subtype.val ((Finset.equivFinOfCardEq (removalSize v)).symm_apply_apply W)⟩

private theorem delete_degree {n : Nat} (G : Graph (n+1)) (v : Fin (n+1)) :
    G.edgeCount=(G.induced (retained v)).edgeCount+degree G v ∧
      ∀ w : Fin n,degree G (retained v w) ≤ degree (G.induced (retained v)) w+1 := by
  classical
  let F := retained v
  let L := (List.finRange n).map F
  have once := (List.nodup_finRange n).map F.injective
  have mem (w : Fin (n+1)) : w∈L ↔ w≠v := by
    exact (show w∈L ↔ w∈Set.range F from by simp [L,Set.mem_range]).trans (range_retained v w)
  have complete : (v::L).Perm (List.finRange (n+1)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨fun h=>(mem v).mp h rfl,once⟩)
      (List.nodup_finRange (n+1))).mpr
    intro w
    by_cases eq : w=v <;> simp [mem,eq]
  have measure := G.edgeCountIn_perm complete
  rw [G.edgeCountIn_finRange] at measure
  change G.degreeIn L v+G.edgeCountIn L=G.edgeCount at measure
  have remainder := G.edgeCountIn_induced F (List.finRange n)
  rw [Graph.edgeCountIn_finRange] at remainder
  change (G.induced (retained v)).edgeCount=G.edgeCountIn L at remainder
  have degreeSplit (u : Fin (n+1)) : degree G u=
      (if G.Adj u v then 1 else 0)+G.degreeIn L u := by
    have sum := complete.countP_eq (p:=fun y=>decide (G.Adj u y))
    simp only [List.countP_cons,decide_eq_true_eq] at sum
    change degree G u=(if G.Adj u v then 1 else 0)+G.degreeIn L u
    unfold degree Graph.degreeIn
    omega
  refine ⟨?_,?_⟩
  · rw [degreeSplit,ite_eq_right (G.loopless v),Nat.zero_add,remainder]
    omega
  intro w
  change degree G (F w)≤degree (G.induced F) w+1
  have same : degree (G.induced F) w=G.degreeIn L (F w) := by
    unfold degree Graph.degreeIn L
    rw [List.countP_map]
    apply List.countP_congr
    intro x _
    rfl
  rw [degreeSplit,←same]
  split <;> omega


def target (m : Nat) : Nat := if m≤12 then 33 else 5*m-28+(m-22)
def cutoff (m : Nat) : Nat := if m≤12 then 0 else if m=13 then 5 else if m≤22 then 6 else 7

structure Dense {m : Nat} (G : Graph m) : Prop where
  size : 12≤m
  total : target m≤G.edgeCount
  high : ∀ x,cutoff m≤degree G x
  split : G.Bipartite

theorem height {n : Nat} (G : Graph n) (lo : 13≤n) (hi : n≤25)
    (density : target n≤G.edgeCount) (minimum : ∀ x,cutoff n≤degree G x)
    (absent : ¬ContainsExact G 7) : G.Bipartite := by
  by_cases case13 : n=13
  · subst n
    by_contra bad
    have up := C7OrderThirteenExtremal.nonbipartite_cap G bad absent
    have : target 13=37 := by decide
    omega
  apply C7HighDegree.bipartite G (d:=cutoff n) _ _ minimum absent <;>
    unfold cutoff <;> split_ifs <;> omega

theorem extract {n : Nat} (G : Graph n) (lo : 13≤n) (hi : n≤25)
    (density : target n≤G.edgeCount) (absent : ¬ContainsExact G 7) :
    ∃ m,∃ f : Fin m ↪ Fin n,Dense (G.induced f) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases high : ∀ x,cutoff (n+1)≤degree G x
    · refine ⟨n+1,Function.Embedding.refl _,?_⟩
      have same : G.induced (Function.Embedding.refl _)=G := by cases G;rfl
      rw [same]
      exact ⟨by omega,density,high,height G lo hi density high absent⟩
    push Not at high
    obtain ⟨x,hx⟩ := high
    let f := retained x
    have total := (delete_degree G x).1
    have reduced : target n≤(G.induced f).edgeCount := by
      unfold f
      unfold target at density ⊢
      unfold cutoff at hx
      split_ifs at density hx ⊢ <;> omega
    by_cases small : n=12
    · subst n
      have bip : G.Bipartite := by
        by_contra bad
        have upper := C7OrderThirteenExtremal.nonbipartite_cap G bad absent
        have : target (12+1)=37 := by decide
        omega
      obtain ⟨g,proper⟩ := bip
      exact ⟨12,f,by decide,reduced,fun _=>Nat.zero_le _,g∘f,fun a b e=>proper _ _ e⟩
    have smaller : ¬ContainsExact (G.induced f) 7 := by
      rintro ⟨h,once,ring⟩
      exact absent ⟨f∘h,f.injective.comp once,ring⟩
    obtain ⟨m,g,w⟩ := ih (G.induced f) (by omega) (by omega) reduced smaller
    exact ⟨m,g.trans f,w⟩

theorem core (G : Graph 25) (dense : 100≤G.edgeCount) (absent : ¬ContainsExact G 7) :
    ∃ m,∃ f : Fin m ↪ Fin 25,Dense (G.induced f) :=
  extract G (by decide) (by decide) dense absent

#print axioms core
end Erdos556External.C7CorePeel
