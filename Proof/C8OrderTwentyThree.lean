module
public meta import Lean.PrivateName
import all C8Order23Profiles

/-! Christian Hissibini, private. The actual order-23 graph reduces to
two dense exterior profiles, both forbidden by shortest exterior paths. -/
namespace Erdos556External.C8OrderTwentyThree
open Erdos556 RamseyC9 ExteriorBlockReduction C8ExteriorProfile C8Order23Geometry
  C8Order23Profiles C8NearCompleteExterior
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "order23Inherited21%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

macro "order23Inherited22%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyTwo h.getId))

private theorem rim_budget {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (lo : 12≤m) (hi : m≤22)
    (absent : ¬ContainsExact G 8) :
    G.edgeCountIn ((List.finRange m).map f)≤rimCap m := by
  have count : (G.induced f).edgeCount=G.edgeCountIn ((List.finRange m).map f) := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced]
  rw [← count]
  by_cases full : m=22
  · subst m
    obtain ⟨rows,paid⟩ := C8RimCover.certified22
    exact C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>absent (exact_cycle_of_induced G f once h)) rows paid
  simpa [rimCap,full] using (order23Inherited21% Erdos556External.C8OrderTwentyOne.labelled_cap)
    G f (by omega) (by omega) once rim absent

theorem contains (G : Graph 23) (linked : G.IsTwoConnected) (dense : 112≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have cap := KopylovEven.kopylov_even (m:=6) G (by decide) (by decide) linked short
    have limit : max (Nat.choose (6+1) 2+(6-1)*(23-6-1))
        (Nat.choose (2*6-2) 2+2*(23-2*6+2))=101 := by decide
    rw [limit] at cap
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin 23,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 23 long (by
      intro k known
      obtain ⟨_,label,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,label,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have bound := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have roof : m≤23 := VertexSubset.order_le ⟨m,f,once⟩
  by_cases full : m=23
  · subst m
    obtain ⟨rows,certified⟩ := C8RimCover.certified23
    have cap := C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>absent (exact_cycle_of_induced G f once h)) rows certified
    rw [(order23Inherited21% Erdos556External.C8OrderTwentyOne.spanning_count) G f once] at cap
    omega
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  let contacts := out.map (G.neighbourCountOn f)
  let norm := normal contacts
  have sumSame : norm.sum=contacts.sum := (normal_perm contacts).sum_eq
  have len : out.length=23-m := by omega
  have normLen : norm.length=out.length := by
    change (normal contacts).length=out.length
    rw [(normal_perm contacts).length_eq]
    simp [contacts]
  have capRim := rim_budget G f once rim lo (by omega) absent
  have capProfile : G.edgeCountIn out≤edgeBudget m norm := by
    rw [edge_budget_perm m (normal_perm contacts)]
    exact C8ExteriorProfile.counted G f (by omega) once rim longest out away
  have capSmall : G.edgeCountIn out≤C8SmallExteriorCap.cap norm.length := by
    rw [normLen]
    exact C8SmallExteriorCap.actual G out nd (by omega) absent
  have profileIn : norm∈catalogue (C8Order23Geometry.contactCap m) (23-m) 0 := by
    have lim (c : Nat) (mem : c∈contacts) : c≤C8Order23Geometry.contactCap m := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact contact_bound G f lo once rim longest absent (away v hv)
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
  have paid : 112≤rimCap m+score m norm := by unfold score;omega
  by_cases m15 : m=15
  · subst m
    have edgeBig := m15_edges G f once rim longest out nd away
    have highCount := large_count G f out
    have eight : out.length=8 := len
    have normEight : norm.length=8 := normLen.trans eight
    change (large G f out).length=norm.countP (fun v=>decide (5≤v)) at highCount
    rw [eight,highCount] at edgeBig
    rw [normEight] at outside
    have limit := C8Order23Profiles.fifteen profileIn
    have combos := le_min outside edgeBig
    change G.edgeCountIn ((List.finRange 15).map f)≤54 at capRim
    omega
  by_cases m16 : m=16
  · subst m
    have row : 56≤score 16 norm := by
      change 112≤56+score 16 norm at paid
      omega
    obtain ⟨sumCap,count⟩ := C8Order23Profiles.sixteen profileIn row
    let D := (order23Inherited22% Erdos556External.C8OrderTwentyTwo.selected) G f out 5
    have dLarge : 7≤D.length :=
      ((order23Inherited22% Erdos556External.C8OrderTwentyTwo.chosenSize) G f out 5).symm ▸ count
    have strong (v : Fin 23) (mem : v∈D) : v∈out ∧ G.neighbourCountOn f v=5 :=
      (order23Inherited22% Erdos556External.C8OrderTwentyTwo.chosen).mp mem
    have sub : D⊆out := fun v mem=>(strong v mem).1
    have dNd : D.Nodup := nd.filter _
    have fit : D.length≤out.length := dNd.length_le_of_subset sub
    have missing : deficit G out≤0 := by
      change G.edgeCountIn ((List.finRange 16).map f)≤56 at capRim
      unfold deficit
      rw [len]
      change 21-G.edgeCountIn out≤0
      omega
    have loss := (deficit_subset G D out dNd nd sub).trans missing
    obtain ⟨a,b,P,inD⟩ := path3 G D dNd (by omega) (by omega) (by omega)
    have atA := (strong a (P.first ▸ inD 0)).2
    have atB := (strong b (P.last ▸ inD (Fin.last 3))).2
    exact prohibit G f (by decide) once rim longest P (by decide) (by decide)
      (fun i j=>away _ (sub (inD i)) j) (show 5≤_ by omega) (show 5≤_ by omega)
      (by decide) (by decide)
  by_cases m17 : m=17
  · subst m
    have row : 46≤score 17 norm := by
      change 112≤66+score 17 norm at paid
      omega
    obtain ⟨sumCap,count,allLarge⟩ := C8Order23Profiles.seventeen profileIn row
    let D := (order23Inherited22% Erdos556External.C8OrderTwentyTwo.selected) G f out 6
    have dLarge : 1≤D.length :=
      ((order23Inherited22% Erdos556External.C8OrderTwentyTwo.chosenSize) G f out 6).symm ▸ count
    obtain ⟨a,oneHit⟩ : ∃ a,a∈D := by
      cases h : D with
      | nil => simp [h] at dLarge
      | cons a rest => exact ⟨a,by simp⟩
    have aRaised : a∈out ∧ G.neighbourCountOn f a=6 :=
      (order23Inherited22% Erdos556External.C8OrderTwentyTwo.chosen).mp oneHit
    obtain ⟨b,bOut,different⟩ : ∃ b∈out,b≠a := by
      by_contra no
      have subset : out⊆[a] := by
        intro x hx
        by_contra other
        exact no ⟨x,hx,by simpa using other⟩
      have tooShort := nd.length_le_of_subset subset
      simp only [List.length_cons,List.length_nil] at tooShort
      omega
    have bRaised : 5≤G.neighbourCountOn f b :=
      allLarge _ ((normal_perm contacts).mem_iff.mpr (List.mem_map.mpr ⟨b,bOut,rfl⟩))
    have missing : deficit G out≤1 := by
      change G.edgeCountIn ((List.finRange 17).map f)≤66 at capRim
      unfold deficit
      rw [len]
      change 15-G.edgeCountIn out≤1
      omega
    obtain ⟨P,inExterior⟩ := alongside G out nd (by omega) missing aRaised.1 bOut different.symm
    exact prohibit G f (by decide) once rim longest P (by decide) (by decide)
      (fun i j=>away _ (inExterior i) j) (show 6≤_ by omega) bRaised (by decide) (by decide)
  have regular : m≤14 ∨ 18≤m := by omega
  have upper := ordinary lo (by omega) regular profileIn
  omega

def TriangleBranch : Prop :=
  ∀ n (G : Graph n),24≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8

theorem ramsey_from_triangle24 (triangle : TriangleBranch) : RamseyProperty 8 29 := by
  apply C8OrderTwentyTwo.ramsey_from_triangle23
  intro n G lo hi linked floor dense has
  by_cases near : n=23
  · subst n
    exact contains G linked (by omega)
  exact triangle n G (by omega) hi linked floor dense has

#print axioms contains
#print axioms ramsey_from_triangle24
end Erdos556External.C8OrderTwentyThree
