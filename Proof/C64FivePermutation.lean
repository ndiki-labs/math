module
import all Erdos556External.Even47DetourIncidence

/-! Private Erdős #556 collaboration under Christian Hissibini.
Route one designated interior vertex next to an endpoint while
avoiding a specified unordered pair on six vertices. -/
namespace Erdos556External.C64FivePermutation

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def options : List (Fin 6 → Fin 6) :=
  [(fun i=>match i.val with | 0=>0 | 1=>1 | 2=>2 | 3=>3 | 4=>4 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>1 | 2=>2 | 3=>4 | 4=>3 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>1 | 2=>3 | 3=>2 | 4=>4 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>1 | 2=>3 | 3=>4 | 4=>2 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>1 | 2=>4 | 3=>2 | 4=>3 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>1 | 2=>4 | 3=>3 | 4=>2 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>2 | 2=>1 | 3=>3 | 4=>4 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>2 | 2=>1 | 3=>4 | 4=>3 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>2 | 2=>3 | 3=>1 | 4=>4 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>2 | 2=>3 | 3=>4 | 4=>1 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>2 | 2=>4 | 3=>1 | 4=>3 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>2 | 2=>4 | 3=>3 | 4=>1 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>3 | 2=>1 | 3=>2 | 4=>4 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>3 | 2=>1 | 3=>4 | 4=>2 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>3 | 2=>2 | 3=>1 | 4=>4 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>3 | 2=>2 | 3=>4 | 4=>1 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>3 | 2=>4 | 3=>1 | 4=>2 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>3 | 2=>4 | 3=>2 | 4=>1 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>4 | 2=>1 | 3=>2 | 4=>3 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>4 | 2=>1 | 3=>3 | 4=>2 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>4 | 2=>2 | 3=>1 | 4=>3 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>4 | 2=>2 | 3=>3 | 4=>1 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>4 | 2=>3 | 3=>1 | 4=>2 | _=>5),
   (fun i=>match i.val with | 0=>0 | 1=>4 | 2=>3 | 3=>2 | 4=>1 | _=>5)]

def Works (u v t : Fin 6) (f : Fin 6 → Fin 6) : Prop :=
  f 0=0 ∧ f 5=5 ∧ (f 1=t ∨ f 4=t) ∧ Function.Injective f ∧
    ∀ j : Fin 5,
      ¬(f j.castSucc=u ∧ f j.succ=v) ∧ ¬(f j.castSucc=v ∧ f j.succ=u)

instance (u v t : Fin 6) (f : Fin 6 → Fin 6) : Decidable (Works u v t f) := by
  unfold Works Function.Injective
  infer_instance

private theorem checked :
    ∀ u v t : Fin 6, 0<t.val → t.val<5 → (options.any (fun f=>decide (Works u v t f)))=true := by
  decide +kernel

theorem choose (u v t : Fin 6) (lower : 0<t.val) (upper : t.val<5) :
    ∃ f, Works u v t f := by
  obtain ⟨f,_,valid⟩ := List.any_eq_true.mp (checked u v t lower upper)
  exact ⟨f,of_decide_eq_true valid⟩

#print axioms choose

end Erdos556External.C64FivePermutation
