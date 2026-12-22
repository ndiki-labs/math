module
import all C13SmallCliquePhysicalCut

/-! Christian Hissibini, private. In the empty core case, stop the
deletion at order twice the degree cap and use the bipartite edge bound
on the remaining cut. -/
namespace Erdos556External.C13Order45CutPeel

open RamseyC12 C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C13CliqueSevenCorePeel (erase_row Remaining)
open scoped Classical BigOperators
set_option autoImplicit false

private theorem product {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    directed G A B≤A.card*B.card := by
  rw [directed_rows]
  have each (v : Fin n) (_ : v∈A) : (row G B v).card≤B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have sum := Finset.sum_le_sum each
  rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum

theorem bounded {n : Nat} (G : Graph n) (M L : Finset (Fin n)) (d : Nat)
    (fit : 2*d≤M.card+L.card)
    (empty : ∀ A⊆M,∀ B⊆L,0<A.card+B.card →
      (∃ v∈A,(row G B v).card≤d) ∨ (∃ v∈B,(row G A v).card≤d)) :
    directed G M L≤d*(M.card+L.card-2*d)+d*d := by
  classical
  let P (k : Nat) := ∀ A⊆M,∀ B⊆L,A.card+B.card=k → 2*d≤k →
    directed G A B≤d*(k-2*d)+d*d
  have step (k : Nat) (ih : ∀ j<k,P j) : P k := by
    intro A aSub B bSub size room
    by_cases exactly : k=2*d
    · have prod := product G A B
      have x : A.card≤2*d := by omega
      have y : B.card=2*d-A.card := by omega
      have sq : A.card*B.card≤d*d := by
        have linear : (A.card : Int)+(B.card : Int)=2*d := by omega
        have squares : 0≤((A.card : Int)-d)^2 := sq_nonneg _
        have scaled : (A.card : Int)*(B.card : Int)≤d*d := by nlinarith
        exact_mod_cast scaled
      exact prod.trans (by omega)
    rcases empty A aSub B bSub (by omega) with ⟨v,hv,cap⟩|⟨v,hv,cap⟩
    · let S := A.erase v
      have card : S.card+1=A.card := Finset.card_erase_add_one hv
      have small := ih (S.card+B.card) (by omega) S ((Finset.erase_subset _ _).trans aSub) B bSub rfl (by omega)
      have bill := erase_row G A B hv
      have costs : d*(k-2*d)=d*(S.card+B.card-2*d)+d := by
        rw [show k-2*d=(S.card+B.card-2*d)+1 by omega,Nat.mul_add,Nat.mul_one]
      change directed G A B=directed G S B+(row G B v).card at bill
      omega
    let S := B.erase v
    have card : S.card+1=B.card := Finset.card_erase_add_one hv
    have small := ih (A.card+S.card) (by omega) A aSub S ((Finset.erase_subset _ _).trans bSub) rfl (by omega)
    have bill := erase_row G B A hv
    rw [symmetric G B A,symmetric G (B.erase v) A] at bill
    have costs : d*(k-2*d)=d*(A.card+S.card-2*d)+d := by
      rw [show k-2*d=(A.card+S.card-2*d)+1 by omega,Nat.mul_add,Nat.mul_one]
    change directed G A B=directed G A S+(row G A v).card at bill
    omega
  exact (Nat.strongRecOn (motive:=P) (M.card+L.card) step) M (fun _=>id) L (fun _=>id) rfl fit

theorem triangle {n : Nat} (G : Graph n) (M L : Finset (Fin n)) (size : M.card+L.card=30)
    (empty : ∀ A⊆M,∀ B⊆L,0<A.card+B.card →
      (∃ v∈A,(row G B v).card≤4) ∨ (∃ v∈B,(row G A v).card≤4)) :
    directed G M L≤104 := by
  have charge := bounded G M L 4 (by omega) empty
  rw [size] at charge
  exact charge

theorem fiveClique {n : Nat} (G : Graph n) (M L : Finset (Fin n)) (size : M.card+L.card=28)
    (empty : ∀ A⊆M,∀ B⊆L,0<A.card+B.card →
      (∃ v∈A,(row G B v).card≤3) ∨ (∃ v∈B,(row G A v).card≤3)) :
    directed G M L≤75 := by
  have charge := bounded G M L 3 (by omega) empty
  rw [size] at charge
  exact charge

theorem expose {n : Nat} (G : Graph n) (M L : Finset (Fin n)) (d : Nat)
    (fit : 2*d≤M.card+L.card) :
    directed G M L≤d*(M.card+L.card-2*d)+d*d ∨
    ∃ P : Remaining G M L d d,0<P.left.card+P.right.card := by
  classical
  let P (k : Nat) := ∀ A B : Finset (Fin n),A.card+B.card=k → 2*d≤k →
    directed G A B≤d*(k-2*d)+d*d ∨ ∃ R : Remaining G A B d d,0<R.left.card+R.right.card
  have step (k : Nat) (ih : ∀ j<k,P j) : P k := by
    intro A B size room
    by_cases exactly : k=2*d
    · have prod := product G A B
      have linear : (A.card : Int)+(B.card : Int)=2*d := by omega
      have squares : 0≤((A.card : Int)-d)^2 := sq_nonneg _
      have scaled : (A.card : Int)*(B.card : Int)≤d*d := by nlinarith
      exact .inl (prod.trans (by
        have bound : A.card*B.card≤d*d := by exact_mod_cast scaled
        omega))
    by_cases lowLeft : ∃ v∈A,(row G B v).card≤d
    · obtain ⟨v,hv,cap⟩ := lowLeft
      let S := A.erase v
      have card : S.card+1=A.card := Finset.card_erase_add_one hv
      have bill := erase_row G A B hv
      have costs : d*(k-2*d)=d*(S.card+B.card-2*d)+d := by
        rw [show k-2*d=(S.card+B.card-2*d)+1 by omega,Nat.mul_add,Nat.mul_one]
      change directed G A B=directed G S B+(row G B v).card at bill
      rcases ih (S.card+B.card) (by omega) S B rfl (by omega) with pay|⟨R,hR⟩
      · exact .inl (by omega)
      have delta : d*A.card=d*S.card+d := by rw [←card,Nat.mul_add,Nat.mul_one]
      have previous := R.bill
      exact .inr ⟨⟨R.left,R.right,R.left_sub.trans (Finset.erase_subset _ _),R.right_sub,
        R.liveLeft,R.liveRight,by omega⟩,hR⟩
    by_cases lowRight : ∃ v∈B,(row G A v).card≤d
    · obtain ⟨v,hv,cap⟩ := lowRight
      let S := B.erase v
      have card : S.card+1=B.card := Finset.card_erase_add_one hv
      have bill := erase_row G B A hv
      rw [symmetric G B A,symmetric G (B.erase v) A] at bill
      have costs : d*(k-2*d)=d*(A.card+S.card-2*d)+d := by
        rw [show k-2*d=(A.card+S.card-2*d)+1 by omega,Nat.mul_add,Nat.mul_one]
      change directed G A B=directed G A S+(row G A v).card at bill
      rcases ih (A.card+S.card) (by omega) A S rfl (by omega) with pay|⟨R,hR⟩
      · exact .inl (by omega)
      have delta : d*B.card=d*S.card+d := by rw [←card,Nat.mul_add,Nat.mul_one]
      have previous := R.bill
      exact .inr ⟨⟨R.left,R.right,R.left_sub,R.right_sub.trans (Finset.erase_subset _ _),
        R.liveLeft,R.liveRight,by omega⟩,hR⟩
    push Not at lowLeft lowRight
    exact .inr ⟨⟨A,B,(fun _=>id),(fun _=>id),(fun x hx=>lowLeft x hx),
      (fun x hx=>lowRight x hx),le_rfl⟩,by change 0<A.card+B.card;omega⟩
  exact (Nat.strongRecOn (motive:=P) (M.card+L.card) step) M L rfl fit

#print axioms triangle
#print axioms fiveClique
#print axioms expose
end Erdos556External.C13Order45CutPeel
