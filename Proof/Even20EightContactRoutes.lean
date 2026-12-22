module
import all Even20EightContactBlocks

namespace Erdos556External.Even20EightContactRoutes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd35LocalRoute Even20EightContactBlocks
set_option autoImplicit false
universe u

abbrev Edges (m : Nat) := List (Fin m × Fin m)

def adjacency {m : Nat} (edges : Edges m) (i j : Fin m) : Prop :=
  (i,j)∈edges ∨ (j,i)∈edges

instance {m : Nat} (edges : Edges m) (i j : Fin m) : Decidable (adjacency edges i j) := by
  unfold adjacency
  infer_instance

structure Roads (m : Nat) where
  rows : Fin 8 → Fin m
  edges : Edges m
  mask : Fin 8 → Fin 8 → Nat
  routes : Fin 8 → Fin 8 → Nat → List (Fin m)

def Roads.conflict {m : Nat} (S : Roads m) : Conflict :=
  fun a b gap=>(S.mask a b).testBit gap

def Roads.Valid {m : Nat} (S : Roads m) (width : Nat) : Prop :=
  ∀ a b : Fin 8,∀ gap : Fin width,S.conflict a b gap.val=true →
    let route := S.routes a b gap.val
    0<route.length ∧ route.length≤gap.val+1 ∧ gap.val≤route.length ∧
      atIndex (S.rows a) route 0=S.rows a ∧
      atIndex (S.rows a) route (route.length-1)=S.rows b ∧
      Chain (S.rows a) route (adjacency S.edges)

instance {m : Nat} (S : Roads m) (width : Nat) : Decidable (S.Valid width) := by
  unfold Roads.Valid
  infer_instance

theorem blocked {V : Type u} {p m w : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (S : Roads m) (valid : S.Valid w)
    (label : Fin m → V) (once : Function.Injective label) (away : ∀ i a,P.vertex i≠label a)
    (physical : ∀ a b,adjacency S.edges a b → G.Adj (label a) (label b))
    (absent : ¬Extends P) (a b : Fin 8) (i j : Fin (p+1))
    (ordered : i.val<j.val) (gap : j.val-i.val<w)
    (chosen : S.conflict a b (j.val-i.val)=true) :
    ¬(G.Adj (label (S.rows a)) (P.vertex i) ∧ G.Adj (label (S.rows b)) (P.vertex j)) := by
  rintro ⟨enter,leave⟩
  let R := S.routes a b (j.val-i.val)
  have contract := valid a b ⟨j.val-i.val,gap⟩ chosen
  change 0<R.length ∧ R.length≤j.val-i.val+1 ∧ j.val-i.val≤R.length ∧
    atIndex (S.rows a) R 0=S.rows a ∧
    atIndex (S.rows a) R (R.length-1)=S.rows b ∧
    Chain (S.rows a) R (adjacency S.edges) at contract
  obtain ⟨positive,lower,upper,head,tail,chain⟩ := contract
  let n := R.length-1
  have size : R.length=n+1 := by dsimp [n];omega
  obtain ⟨Q,tags⟩ := carrier G label once (S.rows a) R (adjacency S.edges) chain physical n size
  have first : Q.vertex ⟨0,by omega⟩=label (S.rows a) := by rw [tags,head]
  have last : Q.vertex ⟨n,by omega⟩=label (S.rows b) := by rw [tags]; exact congrArg label tail
  have clear (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠Q.vertex j := by
    rw [tags]
    exact away i _
  exact absent (bridge_detour P Q clear i j ordered (by dsimp [n];omega) (by dsimp [n];omega)
    (first.symm ▸ enter.symm) (last.symm ▸ leave))

#print axioms blocked
end Erdos556External.Even20EightContactRoutes
