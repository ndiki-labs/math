module
import Mathlib.Data.Finset.Basic
import all C13ColourSmallCliqueCoreFrontier

/-! Christian Hissibini, private. The exterior at a smaller clique can
have up to thirty-four vertices. Extend the existing finite bound by
counting each physical vertex deletion. -/
namespace Erdos556External.C13SmallCliqueExteriorCaps

open RamseyC12 C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed diagonal)
open C13SixThirtyFastArithmetic (fastCap fastCap_exact)
open scoped Classical BigOperators
set_option autoImplicit false

def cap (m : Nat) : Nat := if m≤31 then fastCap m else m*m/4

theorem paid {n : Nat} (G : Graph n) (S : Finset (Fin n)) (room : S.card≤34)
    (avoid : ¬G.ContainsCycle 13) : G.edgeCountIn S.toList≤cap S.card := by
  classical
  let claim (A : Finset (Fin n)) := A.card≤34 → G.edgeCountIn A.toList≤cap A.card
  suffices claim S from this room
  refine Finset.strongInductionOn (p:=claim) S ?_
  intro S ih size
  by_cases small : S.card≤31
  · have old := C13CliqueSixRemainder.paid G S small avoid
    have rename := fastCap_exact ⟨S.card,by omega⟩
    change C13CliqueSixRemainder.cap S.card=fastCap S.card at rename
    rw [cap,if_pos small,←rename]
    exact old
  have money (z : Fin n) (hz : z∈S) :
      G.edgeCountIn S.toList≤cap (S.card-1)+(row G S z).card := by
    let T := S.erase z
    have sep : Disjoint ({z} : Finset (Fin n)) T := Finset.disjoint_left.mpr (by
      intro x hx h
      obtain rfl := Finset.mem_singleton.mp hx
      exact (Finset.notMem_erase _ _) h)
    have cover : ({z} : Finset (Fin n))∪T=S := by rw [Finset.singleton_union];exact Finset.insert_erase hz
    have tally := (liveEdgeSplit%) G {z} T sep
    rw [cover,directed_rows] at tally
    have empty : G.edgeCountIn ({z} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    rw [empty,Finset.sum_singleton] at tally
    have tSize : T.card=S.card-1 := Finset.card_erase_of_mem hz
    have below := ih T (Finset.erase_ssubset hz) (by rw [tSize];omega)
    have rowCap : (row G T z).card≤(row G S z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    rw [tSize] at below
    omega
  have sum := Finset.sum_le_sum (s:=S) money
  rw [Finset.sum_add_distrib,←directed_rows,diagonal,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at sum
  have cases : S.card=32 ∨ S.card=33 ∨ S.card=34 := by omega
  rcases cases with m|m|m
  · rw [m,show cap (32-1)=240 by decide +kernel] at sum
    rw [m,show cap 32=256 by decide +kernel]
    omega
  · rw [m,show cap (33-1)=256 by decide +kernel] at sum
    rw [m,show cap 33=272 by decide +kernel]
    omega
  rw [m,show cap (34-1)=272 by decide +kernel] at sum
  rw [m,show cap 34=289 by decide +kernel]
  omega

#print axioms paid
end Erdos556External.C13SmallCliqueExteriorCaps
