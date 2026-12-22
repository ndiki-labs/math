module
public meta import Lean.PrivateName
import all C8Order26Contacts
import all C8ExteriorCapSeventeen

/-! Christian Hissibini, private. The equality at one quarter of the
square on 18 vertices is excluded by a maximal rim count. -/
namespace Erdos556External.C8ExteriorCapEighteen
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "eighteenRimFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyFive h.getId))

def cap (n : Nat) : Nat := if n=18 then 80 else C8ExteriorCapSeventeen.cap n

private def potential (s : Nat) : Nat :=
  ([0,1,3,6,10,15,21,22,24,27,31,36,42,49,56,64,72,80] : List Nat)[s]?.getD 0

private theorem matching {p : Nat} (hi : p≤18) : potential (p-1)=cap p := by
  have finite : ∀ q : Fin 19,potential (q.val-1)=cap q.val := by decide +kernel
  exact finite ⟨p,by omega⟩

private theorem connected (G : Graph 18) (linked : G.IsTwoConnected)
    (absent : ¬ContainsExact G 8) : G.edgeCount≤80 := by
  by_contra many
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have bound := KopylovEven.kopylov_even (m:=6) G (by decide) (by decide) linked short
    have number : max (Nat.choose 7 2+5*(18-6-1)) (Nat.choose 10 2+2*(18-12+2))=76 := by decide
    rw [number] at bound
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin 18,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 18 long (by
      intro k known
      obtain ⟨_,labels,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,labels,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have limit := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have roof : m≤18 := VertexSubset.order_le ⟨m,f,once⟩
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  have len : out.length=18-m := by omega
  have inner := (eighteenRimFact% Erdos556External.C8OrderTwentyFive.base)
    G f once rim lo (by omega) absent
  rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced] at inner
  have outer := C8NearCompleteExterior.edge_cap G out
  have cross := CutEdgeBudget.row_sum_le out (G.degreeIn ((List.finRange m).map f))
    (C8Order26Contacts.outlet m) (fun v atOut=>by
      rw [Graph.cycle_degree_eq_contacts]
      exact C8Order26Contacts.bound G f lo once rim longest absent (away _ atOut))
  have all := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append] at all
  rw [len] at cross outer
  have verySmall : C8Order25Profiles.plainCap m+C8NearCompleteExterior.pairs (18-m)+
      (18-m)*C8Order26Contacts.outlet m≤80 := by
    have finite : ∀ q : Fin 19,12≤q.val → C8Order25Profiles.plainCap q.val+
        C8NearCompleteExterior.pairs (18-q.val)+(18-q.val)*C8Order26Contacts.outlet q.val≤80 := by
      decide +kernel
    exact finite ⟨m,by omega⟩ lo
  omega

theorem graph {n : Nat} (G : Graph n) (roof : n≤18) (absence : ¬ContainsExact G 8) :
    G.edgeCount≤cap n := by
  rw [←matching roof]
  apply edge_bound_from_two_connected G absence potential (by decide) (by decide)
  · intro a b h hi
    have finite : ∀ (x y : Fin 18),x.val≤y.val → potential x.val≤potential y.val := by decide +kernel
    exact finite ⟨a,by omega⟩ ⟨b,by omega⟩ h
  · intro a b hi
    have finite : ∀ (x y : Fin 18),x.val+y.val≤17 →
        potential x.val+potential y.val≤potential (x.val+y.val) := by decide +kernel
    have short : a+b≤17 := by omega
    exact finite ⟨a,by omega⟩ ⟨b,by omega⟩ short
  intro p pHi H linked absent
  rw [matching (by omega)]
  by_cases last : p=18
  · subst p
    exact connected H linked absent
  simpa [cap,last] using C8ExteriorCapSeventeen.graph H (by omega) absent

#print axioms graph
end Erdos556External.C8ExteriorCapEighteen
