module
import all RamseyC9.KopylovNine
import all Erdos556.Statement

/-! Christian Hissibini, private. Faithful replay of the five
long-cycle chord witnesses in the order-19 bicolour reduction. -/
namespace Erdos556External.C13LongChordHole

open Erdos556
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

def order (k : Fin 5) : Nat := 15+k.val

private def table : Array (Array Nat) :=
  #[#[0,2,4,1,3,5,7,9,6,8,11,14,12],
    #[0,3,6,2,5,1,4,7,10,14,11,8,12],
    #[0,4,8,3,7,2,6,1,5,10,14,9,13],
    #[0,5,10,4,9,3,8,2,7,12,6,1,13],
    #[0,6,12,5,11,4,10,3,9,2,8,1,7]]

private def rotations : Array (Array Nat) :=
  #[#[0,1,8], #[0,2,5], #[0,1,13], #[0,1,11], #[0,7,7]]

private def witness (k : Fin 5) (r : Fin 3) (i : Fin 13) : Fin (order k) :=
  ⟨((table[k.val]!).getD i.val 0+((rotations[k.val]!).getD r.val 0))%(order k),
    Nat.mod_lt _ (by unfold order;omega)⟩

def isEdge {V : Type} (a b x y : V) : Prop :=
  (a=x ∧ b=y) ∨ (a=y ∧ b=x)

private instance {V : Type} [DecidableEq V] (a b x y : V) : Decidable (isEdge a b x y) := by
  unfold isEdge
  infer_instance

private def goodChord {l : Nat} (a b : Fin l) : Prop :=
  cycleStep a 12=b ∨ cycleStep b 12=a ∨ cycleStep a 13=b ∨ cycleStep b 13=a

private instance {l : Nat} (a b : Fin l) : Decidable (goodChord a b) := by
  unfold goodChord
  infer_instance

private theorem proper_witness : ∀ k r i j,witness k r i=witness k r j → i=j := by
  decide +kernel

private theorem chord_witness : ∀ k r i,goodChord (witness k r i) (witness k r (Erdos556.next i)) := by
  decide +kernel

private theorem rotation_covers : ∀ k,∀ a b : Fin (order k),∃ r : Fin 3,
    ∀ i,¬isEdge a b (witness k r i) (witness k r (Erdos556.next i)) := by
  decide +kernel

theorem excludes {N : Nat} (colour : EdgeColouring N)
    (symm : ∀ u v,colour u v=colour v u) (red green : Fin 3)
    (holeA holeB : Fin N)
    (palette : ∀ u v,u≠v → ¬isEdge holeA holeB u v →
      colour u v=red ∨ colour u v=green)
    (no13 : ¬MonochromaticCycle 13 colour) (no14 : ¬MonochromaticCycle 14 colour)
    (k : Fin 5) (f : Fin (order k)→Fin N) (once : Function.Injective f)
    (rim : ∀ i,colour (f i) (f (Erdos556.next i))=red) : False := by
  classical
  let G := RamseyC9.colourGraph colour symm red
  have rimG (i : Fin (order k)) : G.Adj (f i) (f (cycleStep i 1)) := by
    have nextDistinct : i≠cycleStep i 1 := by
      intro eq
      have values := congrArg Fin.val eq
      change i.val=(i.val+1)%(order k) at values
      have hi := i.isLt
      by_cases wraps : i.val+1=order k
      · rw [wraps,Nat.mod_self] at values
        have width : 15≤order k := by unfold order;omega
        omega
      rw [Nat.mod_eq_of_lt (by omega)] at values
      omega
    exact ⟨fun eq=>nextDistinct (once eq),rim i⟩
  have forbid {a b : Fin (order k)} (different : a≠b) (chord : goodChord a b) : colour (f a) (f b)≠red := by
    intro edge
    have adj : G.Adj (f a) (f b) := ⟨fun eq=>different (once eq),edge⟩
    have finish12 (x : Fin (order k)) (close : G.Adj (f (cycleStep x 12)) (f x)) : False := by
      let P := G.path_along_cycle f once rimG x (show 12<order k by unfold order;omega)
      exact no13 ⟨P.vertex,P.injective,red,fun i=>(G.cycle_embedding_of_closed_path P close i).2⟩
    have finish13 (x : Fin (order k)) (close : G.Adj (f (cycleStep x 13)) (f x)) : False := by
      let P := G.path_along_cycle f once rimG x (show 13<order k by unfold order;omega)
      exact no14 ⟨P.vertex,P.injective,red,fun i=>(G.cycle_embedding_of_closed_path P close i).2⟩
    rcases chord with ab|ba|ab|ba
    · exact finish12 a (ab.symm ▸ G.symmetric adj)
    · exact finish12 b (ba.symm ▸ adj)
    · exact finish13 a (ab.symm ▸ G.symmetric adj)
    exact finish13 b (ba.symm ▸ adj)
  obtain ⟨r,noHole⟩ : ∃ r : Fin 3,∀ i,
      ¬isEdge holeA holeB (f (witness k r i)) (f (witness k r (Erdos556.next i))) := by
    by_cases comes : ∃ a b,f a=holeA ∧ f b=holeB
    · obtain ⟨a,b,aEq,bEq⟩ := comes
      obtain ⟨r,avoid⟩ := rotation_covers k a b
      refine ⟨r,fun i bad=>avoid i ?_⟩
      rcases bad with ⟨p,q⟩|⟨p,q⟩
      · exact Or.inl ⟨once (aEq.trans p),once (bEq.trans q)⟩
      exact Or.inr ⟨once (aEq.trans p),once (bEq.trans q)⟩
    refine ⟨0,fun i bad=>comes ?_⟩
    rcases bad with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨_,_,p.symm,q.symm⟩
    exact ⟨_,_,p.symm,q.symm⟩
  let W := witness k r
  have inj : Function.Injective W := fun i j eq=>proper_witness k r i j eq
  apply no13
  refine ⟨f ∘ W,once.comp inj,green,fun i=>?_⟩
  have index : i≠Erdos556.next i := by decide +revert +kernel
  have ne : W i≠W (Erdos556.next i) := fun eq=>index (inj eq)
  exact (palette _ _ (fun eq=>ne (once eq)) (noHole i)).resolve_left
    (forbid ne (chord_witness k r i))

#print axioms excludes
end Erdos556External.C13LongChordHole
