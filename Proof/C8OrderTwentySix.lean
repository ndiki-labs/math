module
public meta import Lean.PrivateName
import all C8Order26Profiles
import all C8RimCoverOrder25TightData
import all C8HamiltonHighCaps
import all C8ExteriorPathBudget
import all C8Order26Anchor14At6
import all C8Order26Anchor16At5
import all C8Order26Anchor17At4
import all C8Order26Anchor17At6
import all C8Order26Anchor19At5
import all C8Order26Anchor19At6
import all C8Order26Anchor20At6
import all C8Order26Anchor21At7
import all C8Order26Anchor22At7
import all C8Order26Anchor25At10

/-! Christian Hissibini, private. The 26-vertex bound combines the
Hamiltonian reduction with exterior charges for each shorter rim. -/
namespace Erdos556External.C8OrderTwentySix
open Erdos556 RamseyC9 ExteriorBlockReduction C8ExteriorProfile C8Order26Profiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "order26Earlier%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyFive h.getId))

macro "order26Spanning%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

private theorem base {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (lo : 12≤m) (hi : m≤25)
    (avoid : ¬ContainsExact G 8) : (G.induced f).edgeCount≤plainCap m := by
  by_cases largest : m=25
  · subst m
    obtain ⟨rows,valid⟩ := C8RimCover.certified25Tight
    exact C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>avoid (exact_cycle_of_induced G f once h)) rows valid
  simpa [plainCap,largest] using (order26Earlier% Erdos556External.C8OrderTwentyFive.base)
    G f once rim lo (by omega) avoid

private theorem improved {n m k c : Nat} (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (hits : k≤G.neighbourCountOn f x)
    (chosen : (k,c)∈extra m) :
    (G.induced f).edgeCount≤c := by
  by_cases m14 : m=14
  · subst m
    obtain ⟨rfl,rfl⟩ : k=6 ∧ c=32 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound14At6For26 G f once rim longest avoid x away hits
  by_cases m16 : m=16
  · subst m
    obtain ⟨rfl,rfl⟩ : k=5 ∧ c=44 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound16At5For26 G f once rim longest avoid x away hits
  by_cases m17 : m=17
  · subst m
    have cases : (k=4 ∧ c=63) ∨ (k=6 ∧ c=51) := by simpa [extra] using chosen
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8AnchorProfile.bound17At4For26 G f once rim longest avoid x away hits
    · exact C8AnchorProfile.bound17At6For26 G f once rim longest avoid x away hits
  by_cases m19 : m=19
  · subst m
    have cases : (k=5 ∧ c=67) ∨ (k=6 ∧ c=60) := by simpa [extra] using chosen
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8AnchorProfile.bound19At5For26 G f once rim longest avoid x away hits
    · exact C8AnchorProfile.bound19At6For26 G f once rim longest avoid x away hits
  by_cases m20 : m=20
  · subst m
    obtain ⟨rfl,rfl⟩ : k=6 ∧ c=71 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound20At6For26 G f once rim longest avoid x away hits
  by_cases m21 : m=21
  · subst m
    obtain ⟨rfl,rfl⟩ : k=7 ∧ c=78 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound21At7For26 G f once rim longest avoid x away hits
  by_cases m22 : m=22
  · subst m
    obtain ⟨rfl,rfl⟩ : k=7 ∧ c=87 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound22At7For26 G f once rim longest avoid x away hits
  by_cases m25 : m=25
  · subst m
    obtain ⟨rfl,rfl⟩ : k=10 ∧ c=113 := by simpa [extra] using chosen
    exact C8AnchorProfile.bound25At10For26 G f once rim longest avoid x away hits
  simp [extra,m14,m16,m17,m19,m20,m21,m22,m25] at chosen

private theorem rim_payment {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 12≤m) (hi : m≤25) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (out : List (Fin n)) (away : ∀ x∈out,∀ i,x≠f i) :
    (G.induced f).edgeCount≤rimFee m (normal (out.map (G.neighbourCountOn f))) := by
  let profile := normal (out.map (G.neighbourCountOn f))
  have baseline := base G f once rim lo hi avoid
  have paid (spec : Nat × Nat) (mem : spec∈extra m++C8Order25Profiles.anchorSpecs m) : (G.induced f).edgeCount≤entryFee m profile spec := by
    by_cases check : profile.any (fun v=>decide (spec.1≤v))=true
    · obtain ⟨a,aMem,large⟩ := List.any_eq_true.mp check
      obtain ⟨v,vMem,eq⟩ := List.mem_map.mp ((normal_perm _).mem_iff.mp aMem)
      have meet : spec.1≤G.neighbourCountOn f v := eq.symm ▸ of_decide_eq_true large
      have limit : (G.induced f).edgeCount≤spec.2 := by
        rcases List.mem_append.mp mem with new|old
        · exact improved G f once rim longest avoid v (away v vMem) meet new
        exact (order26Earlier% Erdos556External.C8OrderTwentyFive.improved)
          G f once rim longest avoid v (away v vMem) meet old
      simpa [entryFee,check] using limit
    have unknown := Bool.eq_false_of_not_eq_true check
    simpa [entryFee,unknown] using baseline
  have aggregate (specs : List (Nat × Nat)) (sub : specs⊆extra m++C8Order25Profiles.anchorSpecs m) :
      (G.induced f).edgeCount≤(specs.map (entryFee m profile)).foldr min (plainCap m) := by
    induction specs with
    | nil => exact baseline
    | cons spec rest ih =>
      exact le_min (paid spec (sub (by simp))) (ih (fun _ mem=>sub (List.mem_cons_of_mem _ mem)))
  exact aggregate _ (List.Subset.refl _)

theorem contains (G : Graph 26) (linked : G.IsTwoConnected) (dense : 124≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have cap := KopylovEven.kopylov_even (m:=6) G (by decide) (by decide) linked short
    have limit : max (Nat.choose (6+1) 2+(6-1)*(26-6-1))
        (Nat.choose (2*6-2) 2+2*(26-2*6+2))=116 := by decide
    rw [limit] at cap
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin 26,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 26 long (by
      intro k known
      obtain ⟨_,label,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,label,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have bound := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have roof : m≤26 := VertexSubset.order_le ⟨m,f,once⟩
  by_cases full : m=26
  · subst m
    have cap := C8HamiltonPrune.cap26 (G.induced f) rim
      (fun h=>absent (exact_cycle_of_induced G f once h))
    rw [(order26Spanning% Erdos556External.C8OrderTwentyOne.spanning_count) G f once] at cap
    omega
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  let contacts := out.map (G.neighbourCountOn f)
  let norm := normal contacts
  have sumSame : norm.sum=contacts.sum := (normal_perm contacts).sum_eq
  have len : out.length=26-m := by omega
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
  have profileIn : norm∈catalogue (C8Order26Contacts.outlet m) (26-m) 0 := by
    have lim (c : Nat) (mem : c∈contacts) : c≤C8Order26Contacts.outlet m := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact C8Order26Contacts.bound G f lo once rim longest absent (away v hv)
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
  have normalPay : G.edgeCountIn out≤ordinaryExterior m norm :=
    le_min (le_min capSmall capProfile) highPaid
  have outside : G.edgeCountIn out≤exterior m norm := by
    unfold exterior
    split
    · rename_i special
      obtain ⟨rfl,all⟩ := special
      have fixed (v : Fin 26) (mem : v∈out) : G.neighbourCountOn f v=5 := by
        have inNorm : G.neighbourCountOn f v∈norm :=
          (normal_perm contacts).mem_iff.mpr (List.mem_map.mpr ⟨v,mem,rfl⟩)
        exact beq_iff_eq.mp (List.all_eq_true.mp all _ inNorm)
      have pathCap := C8ExteriorPathBudget.actual (d:=4) G out nd (by decide) (by
        intro a b P off
        have ac : a∈out := P.first ▸ off 0
        have bc : b∈out := P.last ▸ off (Fin.last 4)
        exact C8Order23Geometry.prohibit G f (by decide) once rim longest P (by decide) (by decide)
          (fun i j=>away _ (off i) j) (show 5≤_ by rw [fixed a ac]) (show 5≤_ by rw [fixed b bc])
          (by decide) (by decide))
      exact le_min normalPay (by omega)
    exact normalPay
  have paid := C8Order26Profiles.bound lo (by omega) profileIn
  unfold C8Order26Profiles.charge at paid
  change G.edgeCountIn ((List.finRange m).map f)≤rimFee m norm at capRim
  omega

def TriangleBranch : Prop :=
  ∀ n (G : Graph n),27≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8

theorem ramsey_from_triangle27 (triangle : TriangleBranch) : RamseyProperty 8 29 := by
  apply C8OrderTwentyFive.ramsey_from_triangle26
  intro n G lo hi linked floor dense has
  by_cases near : n=26
  · subst n
    exact contains G linked (by omega)
  exact triangle n G (by omega) hi linked floor dense has

def TriangleNonspanning : Prop :=
  ∀ n (G : Graph n),27≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ¬G.HasCycleAtLeast n → ContainsExact G 8

theorem ramsey_from_nonspanning_triangles27 (triangle : TriangleNonspanning) :
    RamseyProperty 8 29 := by
  apply C8HamiltonHighCaps.ramsey_from_nonspanning_triangles
  intro n G lo hi linked floor dense has noHamilton
  by_cases h26 : n=26
  · subst n
    exact contains G linked (by omega)
  exact triangle n G (by omega) hi linked floor dense has noHamilton

#print axioms contains
#print axioms ramsey_from_triangle27
#print axioms ramsey_from_nonspanning_triangles27
end Erdos556External.C8OrderTwentySix
