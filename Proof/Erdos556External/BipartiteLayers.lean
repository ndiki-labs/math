module
import all Erdos556External.BipartiteLayerCleaning

/-! Private #556, Christian Hissibini.
r85: the layer construction preserves both disjoint blue independent
sides and the prescribed exact paths, with at most two lost lower lengths
per layer. Here the actual finite layers and attachments are inputs;
their recruitment and the lower bound on growth remain OPEN obligations.
-/
namespace Erdos556External.BipartiteLayers

open Erdos556 LayerRoutes BipartiteLayerTransport BipartiteLayerCleaning

theorem enlarged_nodup {V : Type u} (sides added : Bool → List V)
    (oldDistinct : ∀ i,(sides i).Nodup) (newDistinct : ∀ i,(added i).Nodup)
    (outside : ∀ i,∀ x ∈ added i,x ∉ pool sides) :
    ∀ i,(grown sides added i).Nodup := by
  have oldIn : ∀ i,∀ x ∈ sides i,x ∈ pool sides := by
    intro i x hx
    cases i
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  intro i
  apply List.nodup_append.mpr
  refine ⟨oldDistinct i,newDistinct i,?_⟩
  intro x hx y hy equal
  exact outside i y hy (equal ▸ oldIn i x hx)

theorem transport_layers {V : Type u} {edge : V → V → Prop}
    (stage additions : Nat → Bool → List V) (lower upper : Nat)
    (symmetric : ∀ {x y},edge x y → edge y x)
    (initial : ExactPaths edge (stage 0) lower upper)
    (next : ∀ t i,stage (t+1) i=grown (stage t) (additions t) i)
    (outside : ∀ t i,∀ x ∈ additions t i,x ∉ pool (stage t))
    (attachments : ∀ t i,∀ x ∈ additions t i,TwoAttachments edge (stage t (!i)) x) :
    ∀ t,ExactPaths edge (stage t) (lower+2*t) upper := by
  intro t
  induction t with
  | zero => simpa using initial
  | succ t ih =>
    have result := transport_layer (stage t) (additions t) (lower+2*t) upper
      symmetric ih (outside t) (attachments t)
    have same : stage (t+1)=grown (stage t) (additions t) := funext (next t)
    rw [same]
    simpa only [show lower+2*(t+1)=lower+2*t+2 by omega] using result

theorem clean_layers {N m lower upper : Nat} (two : 2 ≤ m)
    (stage additions : Nat → Bool → List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) (stage 0) lower upper)
    (initialDistinct : ∀ i,(stage 0 i).Nodup)
    (initialApart : ∀ i,∀ x ∈ stage 0 i,∀ y ∈ stage 0 (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ stage 0 i,∀ y ∈ stage 0 i,x ≠ y → colour x y ≠ blue)
    (next : ∀ t i,stage (t+1) i=grown (stage t) (additions t) i)
    (newDistinct : ∀ t i,(additions t i).Nodup)
    (outside : ∀ t i,∀ x ∈ additions t i,x ∉ pool (stage t))
    (attachments : ∀ t i,∀ x ∈ additions t i,
      TwoAttachments (fun x y => colour x y=blue) (stage t (!i)) x)
    (high : 2*m-1 ≤ upper) (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (layers : Nat) (room : lower+2*layers ≤ 2*m) :
    (∀ i,(stage layers i).Nodup) ∧
      (∀ i,∀ x ∈ stage layers i,∀ y ∈ stage layers (!i),x ≠ y) ∧
      (∀ i,∀ x ∈ stage layers i,∀ y ∈ stage layers i,x ≠ y → colour x y ≠ blue) ∧
      ExactPaths (fun x y => colour x y=blue) (stage layers) (lower+2*layers) upper := by
  have allPaths := transport_layers stage additions lower upper
    (fun {_ _} h => (symmetric _ _).trans h) initialPaths next outside attachments
  have invariants : ∀ t,t ≤ layers →
      (∀ i,(stage t i).Nodup) ∧
      (∀ i,∀ x ∈ stage t i,∀ y ∈ stage t (!i),x ≠ y) ∧
      (∀ i,∀ x ∈ stage t i,∀ y ∈ stage t i,x ≠ y → colour x y ≠ blue) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨initialDistinct,initialApart,initialIndependent⟩
    | succ t ih =>
      intro before
      obtain ⟨distinct,apart,independent⟩ := ih (by omega)
      have same : stage (t+1)=grown (stage t) (additions t) := funext (next t)
      rw [same]
      have low : lower+2*t ≤ 2*m-2 := by omega
      exact ⟨enlarged_nodup (stage t) (additions t) distinct (newDistinct t) (outside t),
        enlarged_apart two (stage t) (additions t) apart colour symmetric blue (allPaths t)
          (by omega) high (outside t) (attachments t) cycleFree,
        enlarged_independent two (stage t) (additions t) apart colour symmetric blue independent
          (allPaths t) low high (outside t) (attachments t) cycleFree⟩
  obtain ⟨distinct,apart,independent⟩ := invariants layers (by omega)
  exact ⟨distinct,apart,independent,allPaths layers⟩

#check enlarged_nodup
#print axioms enlarged_nodup
#check transport_layers
#print axioms transport_layers
#check clean_layers
#print axioms clean_layers

end Erdos556External.BipartiteLayers
