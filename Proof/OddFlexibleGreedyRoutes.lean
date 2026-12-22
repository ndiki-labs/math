module
import all Odd62GreedyRoutes

/-! A path of a prescribed parity can be grown through a dense core.
Count forbidden vertices separately on each shore. Each recursive step
moves to the other shore and consumes exactly one vertex of its old shore. -/
namespace Erdos556External.OddFlexibleGreedyRoutes

open SimpleGraph BipartiteLayerTransport LayerRoutes
open Erdos556.OddWindows Odd62GreedyRoutes
set_option autoImplicit false
universe u

private def Fits {V : Type u} (part : V → Bool) (F : List V) (k capacity : Nat) (x : V) : Prop :=
  ∀ s, used part F s + (k + if part x=s then 1 else 0)/2≤capacity

private theorem fits_step {V : Type u} (part : V → Bool) (F : List V) (k : Nat) {capacity : Nat}
    (x u : V) (pos : 1≤k) (opp : part x≠part u) (fit : Fits part F k capacity x) :
    Fits part (x::F) (k-1) capacity u := by
  intro s
  have h := fit s
  rw [used_cons]
  cases hx : part x <;> cases hu : part u <;> cases s <;> simp_all <;> omega

private def singleton {V : Type u} (G : SimpleGraph V) (x : V) :
    Route G.Adj [x] 0 x x where
  path :=
    { vertex := fun _=>x
      injective := by intro i j _;exact Fin.ext (by omega)
      step := fun i=>Fin.elim0 i }
  starts := rfl
  ends := rfl
  inside := by simp

private theorem trace {V : Type u} (G : SimpleGraph V) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (good : V → Prop) {capacity : Nat}
    (single : ∀ x,good x → ∀ F,used part F (!part x)≤capacity →
      ∃ u,good u ∧ u∉F ∧ G.Adj x u)
    (common : ∀ x y,good x → good y → part x=part y →
      ∀ F,used part F (!part x)≤capacity →
      ∃ u,u∉F ∧ G.Adj x u ∧ G.Adj y u)
    (k : Nat) :
    ∀ x y F,good x → good y → x≠y → x∉F → y∉F → 2≤k →
      parity (part x) (part y) k → Fits part F k capacity x →
      Nonempty (Avoiding G F k x y) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x y F gx gy dif xF yF low proper fit
    have room : used part (x::y::F) (!part x)≤capacity := by
      have h := fit (!part x)
      have opposite : part x≠ !part x := by cases part x <;> decide
      rw [ite_eq_right opposite,Nat.add_zero] at h
      rw [used_cons,used_cons,ite_eq_right opposite,Nat.add_zero]
      split_ifs <;> omega
    by_cases last : k=2
    · subst k
      have same : part x=part y := by
        by_contra h
        simp [parity,h] at proper
      obtain ⟨u,fresh,xu,yu⟩ := common x y gx gy same (x::y::F) room
      simp only [List.mem_cons,not_or] at fresh
      have notx : u∉[x] := by simpa using fresh.1
      have noty : y∉u::[x] := by
        intro h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        exact h.elim (fun eq=>fresh.2.1 eq.symm) (fun eq=>dif eq.symm)
      refine ⟨⟨y::u::[x],((singleton G x).append u notx xu).append y noty yu.symm,?_⟩⟩
      intro v mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact yF
      · exact fresh.2.2
      · exact xF
    · obtain ⟨u,gu,fresh,xu⟩ := single x gx (x::y::F) room
      simp only [List.mem_cons,not_or] at fresh
      have nextF : u∉x::F := fun h=> (List.mem_cons.mp h).elim fresh.1 fresh.2.2
      have yNextF : y∉x::F := fun h=> (List.mem_cons.mp h).elim (fun e=>dif e.symm) yF
      have opp := cross x u xu
      have flip : parity (part u) (part y) (k-1) := by
        cases hx : part x <;> cases hu : part u <;> cases hy : part y <;>
          simp_all [parity] <;> omega
      obtain ⟨tail⟩ := ih (k-1) (by omega) u y (x::F) gu gy fresh.2.1
        nextF yNextF (by omega) flip (fits_step part F k x u (by omega) opp fit)
      have xFresh : x∉tail.pool := fun h=>tail.avoids x h List.mem_cons_self
      let route := tail.route.prepend x xFresh xu
      have avoids : ∀ v∈x::tail.pool,v∉F := by
        intro v mem inF
        rcases List.mem_cons.mp mem with rfl|h
        · exact xF inF
        · exact tail.avoids v h (List.mem_cons_of_mem x inF)
      have result : Nonempty (Avoiding G F (k-1+1) x y) :=
        ⟨⟨x::tail.pool,route,avoids⟩⟩
      simpa only [show k-1+1=k by omega] using result

/-- For arbitrary distinct ends, use one good neighbour at either end.
The interior is then made by alternating greedy choices with a common
neighbour as its last two-edge link. -/
theorem exact_path {V : Type u} (G : SimpleGraph V) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (good : V → Prop) {capacity : Nat}
    (enter : ∀ x (F : List V),F.length≤3 → ∃ u,good u ∧ u∉F ∧ G.Adj x u)
    (single : ∀ x,good x → ∀ F,used part F (!part x)≤capacity →
      ∃ u,good u ∧ u∉F ∧ G.Adj x u)
    (common : ∀ x y,good x → good y → part x=part y →
      ∀ F,used part F (!part x)≤capacity →
      ∃ u,u∉F ∧ G.Adj x u ∧ G.Adj y u)
    (x y : V) (distinct : x≠y) (k : Nat) (lo : 6≤k) (fits : (k-1)/2+2≤capacity)
    (p : parity (part x) (part y) k) :
    ∃ P : Path G.Adj (k+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨k,by omega⟩=y := by
  obtain ⟨a,ga,aFresh,xa⟩ := enter x [x,y] (by simp)
  obtain ⟨b,gb,bFresh,yb⟩ := enter y [a,x,y] (by simp)
  have ab : a≠b := fun e=>bFresh (by simp [←e])
  have ax := cross x a xa
  have by' := cross y b yb
  have flipped : parity (part a) (part b) (k-2) := by
    cases hx : part x <;> cases hy : part y <;> cases ha : part a <;> cases hb : part b <;>
      simp_all [parity] <;> omega
  obtain ⟨core⟩ := trace G part cross good single common (k-2) a b [x,y] ga gb ab aFresh
    (fun h=>bFresh (List.mem_cons_of_mem _ h)) (by omega) flipped (by
      intro s
      have h := used_le_length part [x,y] s
      simp only [List.length_cons,List.length_nil] at h
      split_ifs <;> omega)
  have noX : x∉core.pool := fun h=>core.avoids x h (by simp)
  have noY : y∉x::core.pool := fun h=> (List.mem_cons.mp h).elim
    (fun e=>distinct e.symm) (fun mem=>core.avoids y mem (by simp))
  let route := (core.route.prepend x noX xa).append y noY yb.symm
  let vertex (i : Fin (k+1)) : V := route.path.vertex ⟨i.val,by omega⟩
  refine ⟨⟨vertex,?_,?_⟩,route.starts,?_⟩
  · intro i j eq
    exact Fin.ext (congrArg (fun i : Fin (k-2+1+1+1) => i.val) (route.path.injective eq))
  · intro i
    exact route.path.step ⟨i.val,by omega⟩
  · change route.path.vertex ⟨k,by omega⟩=y
    have same : (⟨k,by omega⟩ : Fin (k-2+1+1+1)) = ⟨k-2+1+1,by omega⟩ :=
      Fin.ext (by change k=k-2+1+1;omega)
    exact (congrArg route.path.vertex same).trans route.ends

#print axioms exact_path
end Erdos556External.OddFlexibleGreedyRoutes
