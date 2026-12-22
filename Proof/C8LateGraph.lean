module
public meta import Lean.PrivateName
import all C8LateProfileBase
import all C8Order27Geometry
import all C8Hamilton28
import all C8LateHamilton14
import all C8LateHamilton15
import all C8LateHamilton16
import all C8LateHamilton18
import all C8LateHamilton20
import all C8LateHamilton21
import all C8LateHamilton22
import all C8LateHamilton23
import all C8LateHamilton24
import all C8LateHamilton25
import all C8LateHamilton26
import all C8LateHamilton27

/-! Christian Hissibini, private. Actual graph consumer for the two latest exterior schedules. -/
namespace Erdos556External.C8LateGraph
open Erdos556 RamseyC9 ExteriorBlockReduction C8ExteriorProfile C8LateProfiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "lateAnchor25%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyFive h.getId))

macro "lateAnchor26%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentySix h.getId))

macro "lateAnchor27%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8Order27Geometry h.getId))

def AnchorEngine (n : Nat) : Prop :=
  ∀ {m k c : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (hits : k≤G.neighbourCountOn f x),
    (k,c)∈extra n m → (G.induced f).edgeCount≤c

def PairEngine (n : Nat) : Prop :=
  ∀ {m : Nat},forcedPair n m=true →
    ∀ (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
      (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
      (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
      (u v : Fin n) (different : u≠v) (uOff : ∀ i,u≠f i) (vOff : ∀ i,v≠f i),
      4≤G.neighbourCountOn f u → 4≤G.neighbourCountOn f v → False

def Table (n : Nat) : Prop :=
  ∀ {m : Nat},12≤m → m<n → ∀ {xs : List Nat},
    xs∈catalogue (C8LateContacts.outlet m) (n-m) 0 → permitted n m xs → charge n m xs<4*n+20

private theorem base {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (lo : 12≤m) (hi : m≤28)
    (avoid : ¬ContainsExact G 8) : (G.induced f).edgeCount≤plainCap m := by
  have hAvoid : ¬ContainsExact (G.induced f) 8 :=
    fun h=>avoid (exact_cycle_of_induced G f once h)

  by_cases m14 : m=14
  · subst m
    exact C8HamiltonPrune.lateCap14 (G.induced f) rim hAvoid
  by_cases m15 : m=15
  · subst m
    exact C8HamiltonPrune.lateCap15 (G.induced f) rim hAvoid
  by_cases m16 : m=16
  · subst m
    exact C8HamiltonPrune.lateCap16 (G.induced f) rim hAvoid
  by_cases m18 : m=18
  · subst m
    exact C8HamiltonPrune.lateCap18 (G.induced f) rim hAvoid
  by_cases m20 : m=20
  · subst m
    exact C8HamiltonPrune.lateCap20 (G.induced f) rim hAvoid
  by_cases m21 : m=21
  · subst m
    exact C8HamiltonPrune.lateCap21 (G.induced f) rim hAvoid
  by_cases m22 : m=22
  · subst m
    exact C8HamiltonPrune.lateCap22 (G.induced f) rim hAvoid
  by_cases m23 : m=23
  · subst m
    exact C8HamiltonPrune.lateCap23 (G.induced f) rim hAvoid
  by_cases m24 : m=24
  · subst m
    exact C8HamiltonPrune.lateCap24 (G.induced f) rim hAvoid
  by_cases m25 : m=25
  · subst m
    exact C8HamiltonPrune.lateCap25 (G.induced f) rim hAvoid
  by_cases m26 : m=26
  · subst m
    exact C8HamiltonPrune.lateCap26 (G.induced f) rim hAvoid
  by_cases m27 : m=27
  · subst m
    exact C8HamiltonPrune.lateCap27 (G.induced f) rim hAvoid
  by_cases m28 : m=28
  · subst m
    exact C8HamiltonPrune.cap28 (G.induced f) rim hAvoid
  simpa [plainCap,m14,m15,m16,m18,m20,m21,m22,m23,m24,m25,m26,m27,m28] using
    (lateAnchor27% Erdos556External.C8OrderTwentySeven.base) G f once rim lo (by omega) avoid

private theorem rim_payment {n m : Nat} (engine : AnchorEngine n) (G : Graph n) (f : Fin m → Fin n)
    (lo : 12≤m) (hi : m≤28) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (out : List (Fin n)) (away : ∀ x∈out,∀ i,x≠f i) :
    (G.induced f).edgeCount≤rimFee n m (normal (out.map (G.neighbourCountOn f))) := by
  let profile := normal (out.map (G.neighbourCountOn f))
  have baseline := base G f once rim lo hi avoid
  have paid (spec : Nat × Nat) (mem : spec∈anchors n m) : (G.induced f).edgeCount≤entryFee m profile spec := by
    by_cases check : profile.any (fun v=>decide (spec.1≤v))=true
    · obtain ⟨a,aMem,large⟩ := List.any_eq_true.mp check
      obtain ⟨v,vMem,eq⟩ := List.mem_map.mp ((normal_perm _).mem_iff.mp aMem)
      have meet : spec.1≤G.neighbourCountOn f v := eq.symm ▸ of_decide_eq_true large
      have limit : (G.induced f).edgeCount≤spec.2 := by
        change spec∈extra n m++C8Order27Profiles.anchors m at mem
        rcases List.mem_append.mp mem with new|old
        · exact engine G f once rim longest avoid v (away v vMem) meet new
        simp only [C8Order27Profiles.anchors,List.append_assoc] at old
        rcases List.mem_append.mp old with from27|earlier
        · exact (lateAnchor27% Erdos556External.C8OrderTwentySeven.improved)
            G f once rim longest avoid v (away v vMem) meet from27
        rcases List.mem_append.mp earlier with from26|from25
        · exact (lateAnchor26% Erdos556External.C8OrderTwentySix.improved)
            G f once rim longest avoid v (away v vMem) meet from26
        exact (lateAnchor25% Erdos556External.C8OrderTwentyFive.improved)
          G f once rim longest avoid v (away v vMem) meet from25
      simpa [entryFee,check] using limit
    have unknown := Bool.eq_false_of_not_eq_true check
    simpa [entryFee,unknown] using baseline
  have aggregate (specs : List (Nat × Nat)) (sub : specs⊆anchors n m) :
      (G.induced f).edgeCount≤(specs.map (entryFee m profile)).foldr min (plainCap m) := by
    induction specs with
    | nil => exact baseline
    | cons spec rest ih =>
      exact le_min (paid spec (sub (by simp))) (ih (fun _ mem=>sub (List.mem_cons_of_mem _ mem)))
  exact aggregate _ (List.Subset.refl _)


private theorem permission {n m : Nat} (pair : PairEngine n) (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (out : List (Fin n)) (nd : out.Nodup) (away : ∀ x∈out,∀ i,x≠f i) :
    permitted n m (normal (out.map (G.neighbourCountOn f))) := by
  intro enabled
  rw [(normal_perm _).countP_eq,List.countP_map,List.countP_eq_length_filter]
  let high := out.filter (fun v=>decide (4≤G.neighbourCountOn f v))
  change high.length≤1
  by_contra fail
  have subset (v : Fin n) (h : v∈high) : v∈out ∧ 4≤G.neighbourCountOn f v := by
    simpa [high] using h
  have ndHigh : high.Nodup := nd.filter _
  obtain ⟨u,v,rest,labels⟩ : ∃ u v rest,high=u::v::rest := by
    cases h : high with
    | nil => simp [h] at fail
    | cons u rest =>
      cases h2 : rest with
      | nil => simp [h,h2] at fail
      | cons v more => exact ⟨u,v,more,by simp [h,h2]⟩
  have one := subset u (by simp [labels])
  have two := subset v (by simp [labels])
  have different : u≠v := by
    rw [labels] at ndHigh
    exact fun h=>(List.nodup_cons.mp ndHigh).1 (by simp [h])
  exact pair enabled G f once rim longest avoid u v different
    (away u one.1) (away v two.1) one.2 two.2


theorem contains {n : Nat} (floor : 28≤n) (roof : n≤29)
    (anchor : AnchorEngine n) (pair : PairEngine n) (table : Table n)
    (G : Graph n) (linked : G.IsTwoConnected) (dense : 4*n+20≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have cap := KopylovEven.kopylov_even (m:=6) G (by decide) (by omega) linked short
    rw [show Nat.choose (6+1) 2=21 by decide,show Nat.choose (2*6-2) 2=45 by decide] at cap
    have admissible : max (21+(6-1)*(n-6-1)) (45+2*(n-2*6+2))<4*n+20 := by
      exact Nat.max_lt.mpr ⟨by omega,by omega⟩
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin n,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible n long (by
      intro k known
      obtain ⟨_,label,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,label,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have bound := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have top : m≤n := VertexSubset.order_le ⟨m,f,once⟩
  by_cases full : m=n
  · subst m
    exact absent (C8HamiltonHighCaps.contains_of_hamiltonian G f once rim
      (by omega) roof dense)
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  let contacts := out.map (G.neighbourCountOn f)
  let norm := normal contacts
  have sumSame : norm.sum=contacts.sum := (normal_perm contacts).sum_eq
  have len : out.length=n-m := by omega
  have normLen : norm.length=out.length := by
    change (normal contacts).length=out.length
    rw [(normal_perm contacts).length_eq]
    simp [contacts]
  have capRim := rim_payment anchor G f lo (by omega) once rim longest absent out away
  have rimCount : (G.induced f).edgeCount=G.edgeCountIn ((List.finRange m).map f) := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced]
  rw [rimCount] at capRim
  have capProfile : G.edgeCountIn out≤edgeBudget m norm := by
    rw [edge_budget_perm m (normal_perm contacts)]
    exact C8ExteriorProfile.counted G f (by omega) once rim longest out away
  have capSmall : G.edgeCountIn out≤C8ExteriorCapSeventeen.cap norm.length := by
    rw [normLen]
    exact C8ExteriorCapSeventeen.actual G out nd (by omega) absent
  have profileIn : norm∈catalogue (C8LateContacts.outlet m) (n-m) 0 := by
    have lim (c : Nat) (mem : c∈contacts) : c≤C8LateContacts.outlet m := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact C8LateContacts.bound G f lo once rim longest absent (away v hv)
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
    have cap := C8LateMarkedBudget.actual G f lo once rim longest absent out nd (by omega) away
    unfold markedExterior
    rw [normLen]
    exact cap
  have trimPay (k : Nat) (mem : k∈trimSpec n m) :
      G.edgeCountIn out≤C8ExteriorProfileCuts.fee m k norm :=
    C8ExteriorProfileCuts.actual G f (by omega) once rim longest out nd away
      (trim_positive mem)
  have outside : G.edgeCountIn out≤exterior n m norm := by
    apply C8ProfileCostChecks.all_lower (parts n m norm) (baseExterior norm) (G.edgeCountIn out) capSmall
    intro v member
    simp only [parts,List.mem_cons] at member
    rcases member with rfl|rfl|rfl|other
    · exact markPay
    · exact highPaid
    · exact capProfile
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp other
    exact trimPay k mem
  have permit := permission pair G f once rim longest absent out nd away
  have paid := table lo (by omega) profileIn permit
  unfold C8LateProfiles.charge at paid
  change G.edgeCountIn ((List.finRange m).map f)≤rimFee n m norm at capRim
  omega


#print axioms contains
end Erdos556External.C8LateGraph
