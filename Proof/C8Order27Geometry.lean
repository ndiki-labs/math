module
public meta import Lean.PrivateName
import all C8Order27ProfileBase
import all C8Order27Anchor14At5
import all C8Order27Anchor17At7
import all C8Hamilton17
import all C8Hamilton19
import all C8Hamilton20
import all C8Hamilton21
import all C8Hamilton22
import all C8Hamilton23
import all C8Hamilton24
import all C8Hamilton25
import all C8HamiltonHighCaps

/-! Christian Hissibini, private. The 27-vertex bound from the
Hamiltonian reduction and the final charges for shorter rims. -/
namespace Erdos556External.C8OrderTwentySeven
open Erdos556 RamseyC9 ExteriorBlockReduction C8ExteriorProfile C8Order27Profiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "order27Earlier%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentySix h.getId))

macro "order27EarlierAnchor%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyFive h.getId))

private theorem base {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (lo : 12≤m) (hi : m≤26)
    (avoid : ¬ContainsExact G 8) : (G.induced f).edgeCount≤plainCap m := by
  have hAvoid : ¬ContainsExact (G.induced f) 8 :=
    fun h=>avoid (exact_cycle_of_induced G f once h)
  by_cases m17 : m=17
  · subst m
    exact C8HamiltonPrune.cap17 (G.induced f) rim hAvoid
  by_cases m19 : m=19
  · subst m
    exact C8HamiltonPrune.cap19 (G.induced f) rim hAvoid
  by_cases m20 : m=20
  · subst m
    exact C8HamiltonPrune.cap20 (G.induced f) rim hAvoid
  by_cases m21 : m=21
  · subst m
    exact C8HamiltonPrune.cap21 (G.induced f) rim hAvoid
  by_cases m22 : m=22
  · subst m
    exact C8HamiltonPrune.cap22 (G.induced f) rim hAvoid
  by_cases m23 : m=23
  · subst m
    exact C8HamiltonPrune.cap23 (G.induced f) rim hAvoid
  by_cases m24 : m=24
  · subst m
    exact C8HamiltonPrune.cap24 (G.induced f) rim hAvoid
  by_cases m25 : m=25
  · subst m
    exact C8HamiltonPrune.cap25 (G.induced f) rim hAvoid
  by_cases m26 : m=26
  · subst m
    exact C8HamiltonPrune.cap26 (G.induced f) rim hAvoid
  simpa [plainCap,m17,m19,m20,m21,m22,m23,m24,m25,m26] using
    (order27Earlier% Erdos556External.C8OrderTwentySix.base) G f once rim lo (by omega) avoid

private theorem improved {n m k c : Nat} (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (hits : k≤G.neighbourCountOn f x)
    (chosen : (k,c)∈extra m) :
    (G.induced f).edgeCount≤c := by
  by_cases m14 : m=14
  · subst m
    obtain ⟨rfl,rfl⟩ : k=5 ∧ c=31 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound14At5For27 G f once rim longest avoid x away hits
  by_cases m17 : m=17
  · subst m
    obtain ⟨rfl,rfl⟩ : k=7 ∧ c=50 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound17At7For27 G f once rim longest avoid x away hits
  simp [extra,m14,m17] at chosen

private theorem rim_payment {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 12≤m) (hi : m≤26) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (out : List (Fin n)) (away : ∀ x∈out,∀ i,x≠f i) :
    (G.induced f).edgeCount≤rimFee m (normal (out.map (G.neighbourCountOn f))) := by
  let profile := normal (out.map (G.neighbourCountOn f))
  have baseline := base G f once rim lo hi avoid
  have paid (spec : Nat × Nat) (mem : spec∈anchors m) : (G.induced f).edgeCount≤entryFee m profile spec := by
    by_cases check : profile.any (fun v=>decide (spec.1≤v))=true
    · obtain ⟨a,aMem,large⟩ := List.any_eq_true.mp check
      obtain ⟨v,vMem,eq⟩ := List.mem_map.mp ((normal_perm _).mem_iff.mp aMem)
      have meet : spec.1≤G.neighbourCountOn f v := eq.symm ▸ of_decide_eq_true large
      have limit : (G.induced f).edgeCount≤spec.2 := by
        simp only [anchors,List.append_assoc] at mem
        rcases List.mem_append.mp mem with new|old
        · exact improved G f once rim longest avoid v (away v vMem) meet new
        rcases List.mem_append.mp old with last|prior
        · exact (order27Earlier% Erdos556External.C8OrderTwentySix.improved)
            G f once rim longest avoid v (away v vMem) meet last
        exact (order27EarlierAnchor% Erdos556External.C8OrderTwentyFive.improved)
          G f once rim longest avoid v (away v vMem) meet prior
      simpa [entryFee,check] using limit
    have unknown := Bool.eq_false_of_not_eq_true check
    simpa [entryFee,unknown] using baseline
  have aggregate (specs : List (Nat × Nat)) (sub : specs⊆anchors m) :
      (G.induced f).edgeCount≤(specs.map (entryFee m profile)).foldr min (plainCap m) := by
    induction specs with
    | nil => exact baseline
    | cons spec rest ih =>
      exact le_min (paid spec (sub (by simp))) (ih (fun _ mem=>sub (List.mem_cons_of_mem _ mem)))
  exact aggregate _ (List.Subset.refl _)

theorem contains_from_budget
    (table : ∀ {m : Nat},12≤m → m≤26 → ∀ {xs : List Nat},
      xs∈catalogue (C8Order27Contacts.outlet m) (27-m) 0 → charge m xs<128)
    (G : Graph 27) (linked : G.IsTwoConnected) (dense : 128≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have cap := KopylovEven.kopylov_even (m:=6) G (by decide) (by decide) linked short
    have limit : max (Nat.choose (6+1) 2+(6-1)*(27-6-1))
        (Nat.choose (2*6-2) 2+2*(27-2*6+2))=121 := by decide
    rw [limit] at cap
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin 27,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 27 long (by
      intro k known
      obtain ⟨_,label,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,label,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have bound := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have roof : m≤27 := VertexSubset.order_le ⟨m,f,once⟩
  by_cases full : m=27
  · subst m
    exact absent (C8HamiltonHighCaps.contains_of_hamiltonian G f once rim
      (by decide) (by decide) (by omega))
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  let contacts := out.map (G.neighbourCountOn f)
  let norm := normal contacts
  have sumSame : norm.sum=contacts.sum := (normal_perm contacts).sum_eq
  have len : out.length=27-m := by omega
  have normLen : norm.length=out.length := by
    change (normal contacts).length=out.length
    rw [(normal_perm contacts).length_eq]
    simp [contacts]
  have capRim := rim_payment G f lo (by omega) once rim longest absent out away
  have rimCount : (G.induced f).edgeCount=G.edgeCountIn ((List.finRange m).map f) := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced]
  rw [rimCount] at capRim
  have capProfile : G.edgeCountIn out≤edgeBudget m norm := by
    rw [edge_budget_perm m (normal_perm contacts)]
    exact C8ExteriorProfile.counted G f (by omega) once rim longest out away
  have capSmall : G.edgeCountIn out≤C8ExteriorCapSeventeen.cap norm.length := by
    rw [normLen]
    exact C8ExteriorCapSeventeen.actual G out nd (by omega) absent
  have profileIn : norm∈catalogue (C8Order27Contacts.outlet m) (27-m) 0 := by
    have lim (c : Nat) (mem : c∈contacts) : c≤C8Order27Contacts.outlet m := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact C8Order27Contacts.bound G f lo once rim longest absent (away v hv)
    have use := C8ExteriorProfile.profile _ contacts lim
    simpa only [contacts,List.length_map,len,norm] using use
  have rowEq : (out.map (G.degreeIn ((List.finRange m).map f))).sum=norm.sum := by
    rw [sumSame]
    congr 1
    apply List.map_congr_left
    intro v _
    exact G.cycle_degree_eq_contacts f v
  have split := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append,rowEq] at split
  have highPaid := C8Order26Wedges.high_edges G f lo once rim longest out nd away
  have highCount := C8Order26Wedges.large_count G f out
  change (C8Order26Wedges.large G f out).length=
    norm.countP (fun v=>decide (C8Order26Wedges.level m≤v)) at highCount
  rw [highCount,←normLen] at highPaid
  have markPay : G.edgeCountIn out≤markedExterior m norm := by
    have cap := C8Order27MarkedBudget.actual G f lo once rim longest absent out nd (by omega) away
    unfold markedExterior
    rw [normLen]
    exact cap
  have trimPay (k : Nat) (mem : k∈trimSpec m) :
      G.edgeCountIn out≤C8ExteriorProfileCuts.fee m k norm :=
    C8ExteriorProfileCuts.actual G f (by omega) once rim longest out nd away
      (trimSpec_positive mem)
  have outside : G.edgeCountIn out≤exterior m norm := by
    apply C8ProfileCostChecks.all_lower (parts m norm) (baseExterior norm) (G.edgeCountIn out) capSmall
    intro v member
    simp only [parts,List.mem_cons] at member
    rcases member with rfl|rfl|rfl|other
    · exact markPay
    · exact highPaid
    · exact capProfile
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp other
    exact trimPay k mem
  have paid := table lo (by omega) profileIn
  unfold C8Order27Profiles.charge at paid
  change G.edgeCountIn ((List.finRange m).map f)≤rimFee m norm at capRim
  omega

#print axioms contains_from_budget
end Erdos556External.C8OrderTwentySeven
