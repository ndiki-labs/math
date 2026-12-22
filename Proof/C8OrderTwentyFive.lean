module
public meta import Lean.PrivateName
import all C8Order25Profiles
import all C8RimCoverOrder25Data
import all C8Order25Anchor12At4
import all C8Order25Anchor13At4
import all C8Order25Anchor15At4
import all C8Order25Anchor16At5
import all C8Order25Anchor17At4
import all C8Order25Anchor17At5
import all C8Order25Anchor17At6
import all C8Order25Anchor18At5
import all C8Order25Anchor18At6
import all C8Order25Anchor19At6

/-! Christian Hissibini, private. Several anchor thresholds share the
same certified longest-cycle decomposition at order 25. -/
namespace Erdos556External.C8OrderTwentyFive
open Erdos556 RamseyC9 ExteriorBlockReduction C8ExteriorProfile C8Order25Profiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "order25Earlier%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyFour h.getId))

macro "order25Spanning%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

private theorem base {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (lo : 12≤m) (hi : m≤24)
    (avoid : ¬ContainsExact G 8) : (G.induced f).edgeCount≤plainCap m := by
  by_cases largest : m=24
  · subst m
    obtain ⟨rows,valid⟩ := C8RimCover.certified24
    exact C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>avoid (exact_cycle_of_induced G f once h)) rows valid
  simpa [plainCap,largest] using (order25Earlier% Erdos556External.C8OrderTwentyFour.base)
    G f once rim lo (by omega) avoid

private theorem improved {n m k c : Nat} (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (hits : k≤G.neighbourCountOn f x)
    (chosen : (k,c)∈anchorSpecs m) :
    (G.induced f).edgeCount≤c := by
  by_cases m12 : m=12
  · subst m
    obtain ⟨rfl,rfl⟩ : k=4 ∧ c=19 := by simpa [anchorSpecs] using chosen
    exact C8AnchorProfile.bound12At4 G f once rim longest avoid x away hits
  by_cases m13 : m=13
  · subst m
    obtain ⟨rfl,rfl⟩ : k=4 ∧ c=29 := by simpa [anchorSpecs] using chosen
    exact C8AnchorProfile.bound13At4 G f once rim longest avoid x away hits
  by_cases m14 : m=14
  · subst m
    obtain ⟨rfl,rfl⟩ : k=4 ∧ c=35 := by simpa [anchorSpecs] using chosen
    exact C8AnchorProfile.bound14 G f once rim longest avoid x away hits
  by_cases m15 : m=15
  · subst m
    have cases : (k=4 ∧ c=46) ∨ (k=5 ∧ c=37) := by simpa [anchorSpecs] using chosen
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8AnchorProfile.bound15At4 G f once rim longest avoid x away hits
    exact C8AnchorProfile.bound15 G f once rim longest avoid x away hits
  by_cases m16 : m=16
  · subst m
    obtain ⟨rfl,rfl⟩ : k=5 ∧ c=49 := by simpa [anchorSpecs] using chosen
    exact C8AnchorProfile.bound16At5 G f once rim longest avoid x away hits
  by_cases m17 : m=17
  · subst m
    have cases : (k=4 ∧ c=65) ∨ (k=5 ∧ c=55) ∨ (k=6 ∧ c=53) := by
      simpa [anchorSpecs] using chosen
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8AnchorProfile.bound17At4 G f once rim longest avoid x away hits
    · exact C8AnchorProfile.bound17At5 G f once rim longest avoid x away hits
    exact C8AnchorProfile.bound17At6 G f once rim longest avoid x away hits
  by_cases m18 : m=18
  · subst m
    have cases : (k=5 ∧ c=59) ∨ (k=6 ∧ c=56) := by simpa [anchorSpecs] using chosen
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8AnchorProfile.bound18At5 G f once rim longest avoid x away hits
    exact C8AnchorProfile.bound18At6 G f once rim longest avoid x away hits
  by_cases m19 : m=19
  · subst m
    obtain ⟨rfl,rfl⟩ : k=6 ∧ c=67 := by simpa [anchorSpecs] using chosen
    exact C8AnchorProfile.bound19At6 G f once rim longest avoid x away hits
  simp [anchorSpecs,m12,m13,m14,m15,m16,m17,m18,m19] at chosen

private theorem rim_payment {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 12≤m) (hi : m≤24) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (out : List (Fin n)) (away : ∀ x∈out,∀ i,x≠f i) :
    (G.induced f).edgeCount≤rimFee m (normal (out.map (G.neighbourCountOn f))) := by
  let profile := normal (out.map (G.neighbourCountOn f))
  have baseline := base G f once rim lo hi avoid
  have paid (spec : Nat × Nat) (mem : spec∈anchorSpecs m) : (G.induced f).edgeCount≤entryFee m profile spec := by
    by_cases check : profile.any (fun v=>decide (spec.1≤v))=true
    · obtain ⟨a,aMem,large⟩ := List.any_eq_true.mp check
      obtain ⟨v,vMem,eq⟩ := List.mem_map.mp ((normal_perm _).mem_iff.mp aMem)
      have limit := improved G f once rim longest avoid v (away v vMem)
        (eq.symm ▸ of_decide_eq_true large) mem
      simpa [entryFee,check] using limit
    have unknown := Bool.eq_false_of_not_eq_true check
    simpa [entryFee,unknown] using baseline
  have aggregate (specs : List (Nat × Nat)) (sub : specs⊆anchorSpecs m) :
      (G.induced f).edgeCount≤(specs.map (entryFee m profile)).foldr min (plainCap m) := by
    induction specs with
    | nil => exact baseline
    | cons spec rest ih =>
      exact le_min (paid spec (sub (by simp))) (ih (fun _ mem=>sub (List.mem_cons_of_mem _ mem)))
  exact aggregate _ (List.Subset.refl _)

theorem contains (G : Graph 25) (linked : G.IsTwoConnected) (dense : 120≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have cap := KopylovEven.kopylov_even (m:=6) G (by decide) (by decide) linked short
    have limit : max (Nat.choose (6+1) 2+(6-1)*(25-6-1))
        (Nat.choose (2*6-2) 2+2*(25-2*6+2))=111 := by decide
    rw [limit] at cap
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin 25,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 25 long (by
      intro k known
      obtain ⟨_,label,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,label,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have bound := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have roof : m≤25 := VertexSubset.order_le ⟨m,f,once⟩
  by_cases full : m=25
  · subst m
    obtain ⟨rows,certified⟩ := C8RimCover.certified25
    have cap := C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>absent (exact_cycle_of_induced G f once h)) rows certified
    rw [(order25Spanning% Erdos556External.C8OrderTwentyOne.spanning_count) G f once] at cap
    omega
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  let contacts := out.map (G.neighbourCountOn f)
  let norm := normal contacts
  have sumSame : norm.sum=contacts.sum := (normal_perm contacts).sum_eq
  have len : out.length=25-m := by omega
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
  have capSmall : G.edgeCountIn out≤C8ExteriorCapThirteen.cap norm.length := by
    rw [normLen]
    exact C8ExteriorCapThirteen.actual G out nd (by omega) absent
  have profileIn : norm∈catalogue (C8Order25Contacts.outlet m) (25-m) 0 := by
    have lim (c : Nat) (mem : c∈contacts) : c≤C8Order25Contacts.outlet m := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact C8Order25Contacts.bound G f lo once rim longest absent (away v hv)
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
  have outside := le_min capSmall capProfile
  have paid := C8Order25Profiles.bound lo (by omega) profileIn
  unfold C8Order25Profiles.charge at paid
  change G.edgeCountIn ((List.finRange m).map f)≤rimFee m norm at capRim
  omega

def TriangleBranch : Prop :=
  ∀ n (G : Graph n),26≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8

theorem ramsey_from_triangle26 (triangle : TriangleBranch) : RamseyProperty 8 29 := by
  apply C8OrderTwentyFour.ramsey_from_triangle25
  intro n G lo hi linked floor dense has
  by_cases near : n=25
  · subst n
    exact contains G linked (by omega)
  exact triangle n G (by omega) hi linked floor dense has

#print axioms contains
#print axioms ramsey_from_triangle26
end Erdos556External.C8OrderTwentyFive
