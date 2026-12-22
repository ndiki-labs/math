module
public meta import Lean.PrivateName
import all TeamC66LongCycle
import all Erdos556External.StrictQuarterCycles

/-! Private Erdős #556 collaboration under Christian Hissibini. Descend
by deleting one low-degree vertex outside a longest cycle, preserving
the actual induced graph and the exact near-quarter threshold. -/
namespace Erdos556External.TeamC66Descent

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

macro "strictFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.StrictQuarterCycles name.getId))

def NearQuarter {n : Nat} (G : Graph n) : Prop :=
  (n-1)*(n-1)+4 < 4*G.edgeCount

def BoolBipartite {n : Nat} (G : Graph n) : Prop :=
  ∃ part : Fin n → Bool, ∀ x y, G.Adj x y → part x≠part y

theorem exists_terminal_induced {n : Nat} (G : Graph n)
    (density : NearQuarter G) (long : G.HasCycleAtLeast 67) :
    ∃ (s : Nat) (labels : Fin s → Fin n), Function.Injective labels ∧
      67≤s ∧ s≤n ∧ NearQuarter (G.induced labels) ∧
      (ContainsExact (G.induced labels) s ∨
        BoolBipartite (G.induced labels) ∧ (G.induced labels).HasCycleAtLeast 67) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    have longCopy := long
    obtain ⟨clen,large,_,ident,_⟩ := longCopy
    have enough : 67≤n := large.trans (VertexSubset.order_le ⟨clen,_,ident⟩)
    by_cases bip : BoolBipartite G
    · exact ⟨n,id,fun _ _ h => h,enough,Nat.le_refl _,density,.inr ⟨bip,long⟩⟩
    let P (c : Nat) := 67 ≤ c ∧ ∃ cycle : Fin c → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨c,⟨lower,cycle,injective,rim⟩,maximal⟩ :=
      exists_maximal_nat_of_bound P n long (by
        intro c witness
        obtain ⟨_,labels,distinct,_⟩ := witness
        exact VertexSubset.order_le ⟨c,labels,distinct⟩)
    have size : c≤n := VertexSubset.order_le ⟨c,cycle,injective⟩
    by_cases spanning : c=n
    · subst c
      exact ⟨n,id,fun _ _ h => h,enough,Nat.le_refl _,density,.inl ⟨cycle,injective,rim⟩⟩
    have longest : ¬ G.HasCycleAtLeast (c+1) := by
      rintro ⟨d,hd,labels,distinct,steps⟩
      have cap := maximal d (show P d from ⟨by omega,labels,distinct,steps⟩)
      omega
    obtain ⟨v,outside,low⟩ := G.exists_low_degree_outside_longest_cycle cycle
      (by omega) injective rim longest (by omega)
    obtain ⟨p,labels,smaller,distinct,smallerCycle,count⟩ :=
      (strictFact% Erdos556External.StrictQuarterCycles.delete_cycle) G cycle injective rim v outside
    have dense : NearQuarter (G.induced labels) := by
      unfold NearQuarter at density ⊢
      have h := Order144Arithmetic.preserve_after_low_degree_deletion
        (n:=n-1) (by omega) density (by omega) count
      simpa only [smaller] using h
    obtain ⟨order,orderDistinct,orderRim⟩ := smallerCycle
    obtain ⟨s,retained,retainedDistinct,sizeLow,sizeHigh,den,terminal⟩ :=
      ih p (by omega) (G.induced labels) dense ⟨c,lower,order,orderDistinct,orderRim⟩
    exact ⟨s,labels ∘ retained,distinct.comp retainedDistinct,sizeLow,by omega,den,terminal⟩

def HamiltonianInput : Prop :=
  ∀ {s : Nat} (G : Graph s), 67≤s → s≤131 → NearQuarter G →
    ¬ BoolBipartite G → ContainsExact G s → ContainsExact G 66

def BipartiteInput : Prop :=
  ∀ {s : Nat} (G : Graph s), 67≤s → s≤131 → NearQuarter G →
    BoolBipartite G → G.HasCycleAtLeast 67 → ContainsExact G 66

theorem exceptional_cap (hamiltonian : HamiltonianInput) (bipartite : BipartiteInput)
    (G : Graph 131) (absent : ¬ ContainsExact G 66) : G.edgeCount≤4226 := by
  by_contra! edges
  have long := TeamC66LongCycle.exists_long_cycle G (by omega)
  have over : G.HasCycleAtLeast 67 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=66
    · subst c
      exact (absent ⟨cycle,injective,rim⟩).elim
    exact ⟨c,by omega,cycle,injective,rim⟩
  have initial : NearQuarter G := by
    unfold NearQuarter
    omega
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,dense,terminal⟩ :=
    exists_terminal_induced G initial over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases sides : BoolBipartite (G.induced labels)
  · apply bipartite (G.induced labels) sizeLow sizeHigh dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact hamiltonian (G.induced labels) sizeLow sizeHigh dense sides
      (terminal.resolve_right (fun h => sides h.1))

#print axioms exists_terminal_induced
#print axioms exceptional_cap

end Erdos556External.TeamC66Descent
