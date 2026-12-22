module
public meta import Lean.PrivateName
import all C8Order24Profiles
import all C8RimCoverOrder24Data
import all C8AnchorData14
import all C8AnchorData15
import all C8AnchorData16
import all C8AnchorData17
import all C8AnchorData18

/-! Christian Hissibini, private. Order 24 is paid by the exterior and
one normalized attachment profile for the longest rim. -/
namespace Erdos556External.C8OrderTwentyFour
open Erdos556 RamseyC9 ExteriorBlockReduction C8ExteriorProfile C8Order24Profiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "order24Earlier%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyThree h.getId))

macro "order24Spanning%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

private theorem base {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (lo : 12≤m) (hi : m≤23)
    (avoid : ¬ContainsExact G 8) : (G.induced f).edgeCount≤plainCap m := by
  by_cases largest : m=23
  · subst m
    obtain ⟨rows,valid⟩ := C8RimCover.certified23
    exact C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>avoid (exact_cycle_of_induced G f once h)) rows valid
  have old := (order24Earlier% Erdos556External.C8OrderTwentyThree.rim_budget)
    G f once rim lo (by omega) avoid
  have count : (G.induced f).edgeCount=G.edgeCountIn ((List.finRange m).map f) := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced]
  rw [count]
  simpa [plainCap,largest,C8Order23Profiles.rimCap] using old

private theorem improved {n m k c : Nat} (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (hits : k≤G.neighbourCountOn f x)
    (chosen : anchorSpec m=some (k,c)) :
    (G.induced f).edgeCount≤c := by
  have which : m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 := by
    by_contra impossible
    have a : m≠14 := fun e=>impossible (Or.inl e)
    have b : m≠15 := fun e=>impossible (Or.inr (Or.inl e))
    have d : m≠16 := fun e=>impossible (Or.inr (Or.inr (Or.inl e)))
    have s : m≠17 := fun e=>impossible (Or.inr (Or.inr (Or.inr (Or.inl e))))
    have t : m≠18 := fun e=>impossible (Or.inr (Or.inr (Or.inr (Or.inr e))))
    simp [anchorSpec,a,b,d,s,t] at chosen
  rcases which with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨rfl,rfl⟩ : 4=k ∧ 35=c := by simpa [anchorSpec] using chosen
    exact C8AnchorProfile.bound14 G f once rim longest avoid x away hits
  · obtain ⟨rfl,rfl⟩ : 5=k ∧ 37=c := by simpa [anchorSpec] using chosen
    exact C8AnchorProfile.bound15 G f once rim longest avoid x away hits
  · obtain ⟨rfl,rfl⟩ : 5=k ∧ 53=c := by simpa [anchorSpec] using chosen
    exact C8AnchorProfile.bound16 G f once rim longest avoid x away hits
  · obtain ⟨rfl,rfl⟩ : 5=k ∧ 58=c := by simpa [anchorSpec] using chosen
    exact C8AnchorProfile.bound17 G f once rim longest avoid x away hits
  obtain ⟨rfl,rfl⟩ : 6=k ∧ 64=c := by simpa [anchorSpec] using chosen
  exact C8AnchorProfile.bound18 G f once rim longest avoid x away hits

private theorem rim_payment {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 12≤m) (hi : m≤23) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (out : List (Fin n)) (away : ∀ x∈out,∀ i,x≠f i) :
    (G.induced f).edgeCount≤rimFee m (normal (out.map (G.neighbourCountOn f))) := by
  let profile := normal (out.map (G.neighbourCountOn f))
  change (G.induced f).edgeCount≤rimFee m profile
  rcases selected : anchorSpec m with _|⟨level,cap⟩
  · simpa [rimFee,selected] using base G f once rim lo hi avoid
  by_cases found : profile.any (fun v=>decide (level≤v))=true
  · obtain ⟨a,aMem,large⟩ := List.any_eq_true.mp found
    obtain ⟨v,vMem,eq⟩ := List.mem_map.mp ((normal_perm _).mem_iff.mp aMem)
    have cap := improved G f once rim longest avoid v (away v vMem)
      (eq.symm ▸ of_decide_eq_true large) selected
    simpa [rimFee,selected,found] using cap
  have unknown := Bool.eq_false_of_not_eq_true found
  simpa [rimFee,selected,unknown] using base G f once rim lo hi avoid

theorem contains (G : Graph 24) (linked : G.IsTwoConnected) (dense : 116≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have cap := KopylovEven.kopylov_even (m:=6) G (by decide) (by decide) linked short
    have limit : max (Nat.choose (6+1) 2+(6-1)*(24-6-1))
        (Nat.choose (2*6-2) 2+2*(24-2*6+2))=106 := by decide
    rw [limit] at cap
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin 24,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 24 long (by
      intro k known
      obtain ⟨_,label,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,label,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have bound := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have roof : m≤24 := VertexSubset.order_le ⟨m,f,once⟩
  by_cases full : m=24
  · subst m
    obtain ⟨rows,certified⟩ := C8RimCover.certified24
    have cap := C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>absent (exact_cycle_of_induced G f once h)) rows certified
    rw [(order24Spanning% Erdos556External.C8OrderTwentyOne.spanning_count) G f once] at cap
    omega
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  let contacts := out.map (G.neighbourCountOn f)
  let norm := normal contacts
  have sumSame : norm.sum=contacts.sum := (normal_perm contacts).sum_eq
  have len : out.length=24-m := by omega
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
  have profileIn : norm∈catalogue (C8AnchorContacts.outlet m) (24-m) 0 := by
    have lim (c : Nat) (mem : c∈contacts) : c≤C8AnchorContacts.outlet m := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact C8AnchorContacts.bound G f lo once rim longest absent (away v hv)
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
  have paid := C8Order24Profiles.bound lo (by omega) profileIn
  unfold C8Order24Profiles.charge at paid
  change G.edgeCountIn ((List.finRange m).map f)≤rimFee m norm at capRim
  omega

def TriangleBranch : Prop :=
  ∀ n (G : Graph n),25≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8

theorem ramsey_from_triangle25 (triangle : TriangleBranch) : RamseyProperty 8 29 := by
  apply C8OrderTwentyThree.ramsey_from_triangle24
  intro n G lo hi linked floor dense has
  by_cases near : n=24
  · subst n
    exact contains G linked (by omega)
  exact triangle n G (by omega) hi linked floor dense has

#print axioms contains
#print axioms ramsey_from_triangle25
end Erdos556External.C8OrderTwentyFour
