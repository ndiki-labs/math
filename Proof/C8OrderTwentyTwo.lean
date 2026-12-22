module
public meta import Lean.PrivateName
import all C8Order22Profiles

/-! Christian Hissibini, private. At order 22, two exceptional longest
cycle profiles force exterior paths incompatible with maximality. -/
namespace Erdos556External.C8OrderTwentyTwo
open Erdos556 RamseyC9 ExteriorBlockReduction C8ExteriorProfile
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "order21Certified%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

private theorem twelve (G : Graph 22) (f : Fin 12 → Fin 22)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 13) (absent : ¬ContainsExact G 8) :
    G.edgeCount≤107 := by
  classical
  obtain ⟨v,away,low⟩ := G.exists_low_degree_outside_longest_cycle f (by decide) once rim longest (by decide)
  let rest := (List.finRange 22).erase v
  let label (i : Fin rest.length) : Fin 22 := rest[i.val]
  let H := G.induced label
  have size : rest.length=21 := by simp [rest]
  have nd : rest.Nodup := (List.nodup_finRange _).erase _
  have inj : Function.Injective label :=
    fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
  have listed : (List.finRange rest.length).map label=rest := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have lift (i : Fin 12) : ∃ j : Fin rest.length,label j=f i := by
    have keep : f i∈rest := (List.mem_erase_of_ne (away i).symm).mpr (List.mem_finRange _)
    rw [← listed] at keep
    obtain ⟨j,_,e⟩ := List.mem_map.mp keep
    exact ⟨j,e⟩
  let inner (i : Fin 12) := Classical.choose (lift i)
  have linked (i : Fin 12) : label (inner i)=f i := Classical.choose_spec (lift i)
  have inInj : Function.Injective inner :=
    fun i j e=>once ((linked i).symm.trans ((congrArg label e).trans (linked j)))
  have inRim (i : Fin 12) : H.Adj (inner i) (inner (cycleStep i 1)) := by
    change G.Adj (label (inner i)) (label (inner (cycleStep i 1)))
    simpa only [linked] using rim i
  have inLongest : ¬H.HasCycleAtLeast 13 := by
    rintro ⟨m,lo,cycle,hi,edges⟩
    exact longest ⟨m,lo,label ∘ cycle,inj.comp hi,edges⟩
  have innerPay := C8OrderTwentyOne.cap rest.length (by omega) H (by decide)
    inner inInj inRim inLongest (fun h=>absent (exact_cycle_of_induced G label inj h))
  have count : H.edgeCount=G.edgeCountIn rest := by
    rw [←H.edgeCountIn_finRange,Graph.edgeCountIn_induced,listed]
  rw [count,size] at innerPay
  have num : (order21Certified% Erdos556External.C8OrderTwentyOne.payment) 12 21=97 := by decide +kernel
  rw [num] at innerPay
  have remove := G.edgeCountIn_erase (List.mem_finRange v)
  change G.edgeCountIn (List.finRange 22)=G.edgeCountIn rest+G.degreeIn (List.finRange 22) v at remove
  rw [Graph.edgeCountIn_finRange] at remove
  omega

private noncomputable def selected {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (out : List (Fin n)) (k : Nat) : List (Fin n) :=
  out.filter (fun x=>decide (G.neighbourCountOn f x=k))

private theorem chosen {n m : Nat} {G : Graph n} {f : Fin m → Fin n}
    {out : List (Fin n)} {k : Nat} {x : Fin n} :
    x∈selected G f out k ↔ x∈out ∧ G.neighbourCountOn f x=k := by simp [selected]

private theorem chosenSize {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (out : List (Fin n)) (k : Nat) :
    (selected G f out k).length=(normal (out.map (G.neighbourCountOn f))).countP (· == k) := by
  rw [(normal_perm _).countP_eq,List.countP_map]
  unfold selected
  rw [←List.countP_eq_length_filter]
  apply List.countP_congr
  intro x _
  simp

private theorem tooLong {n m k d : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 3≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) {out : List (Fin n)} (away : ∀ x∈out,∀ i,x≠f i)
    (path : ∃ a b,∃ P : G.SimplePath d a b,∀ i,P.vertex i∈selected G f out k)
    (positive : 1≤k) (length : 1≤d) (short : d+1≤m) (inconsistent : m<3*k+(d-1)) : False := by
  obtain ⟨a,b,P,inside⟩ := path
  have whereA : a∈selected G f out k := P.first ▸ inside 0
  have whereB : b∈selected G f out k := P.last ▸ inside (Fin.last d)
  have da := (chosen.mp whereA).2
  have db := (chosen.mp whereB).2
  have block := G.exterior_path_contacts_bound f lo once rim longest P length short
    (fun i j=>away _ (chosen.mp (inside i)).1 j) (by omega) (by omega)
  omega

theorem contains (G : Graph 22) (linked : G.IsTwoConnected) (dense : 108≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  have long : G.HasCycleAtLeast 12 := by
    by_contra short
    have cap := KopylovEven.kopylov_even (m:=6) G (by decide) (by decide) linked short
    have limit : max (Nat.choose (6+1) 2+(6-1)*(22-6-1))
        (Nat.choose (2*6-2) 2+2*(22-2*6+2))=96 := by decide
    rw [limit] at cap
    omega
  let eligible (m : Nat) := 12≤m ∧ ∃ f : Fin m → Fin 22,Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨lo,f,once,rim⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 22 long (by
      intro k known
      obtain ⟨_,label,inj,_⟩ := known
      exact VertexSubset.order_le ⟨k,label,inj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,hi,g,inj,edges⟩
    have bound := maximal k ⟨by omega,g,inj,edges⟩
    omega
  have roof : m≤22 := VertexSubset.order_le ⟨m,f,once⟩
  by_cases full : m=22
  · subst m
    obtain ⟨rows,certified⟩ := C8RimCover.certified22
    have cap := C8RimCover.edge_cap (G.induced f) (by decide) rim
      (fun h=>absent (exact_cycle_of_induced G f once h)) rows certified
    rw [(order21Certified% Erdos556External.C8OrderTwentyOne.spanning_count) G f once] at cap
    omega
  by_cases small : m=12
  · subst m
    have impossible := twelve G f once rim longest absent
    omega
  obtain ⟨out,nd,away,_,perm,size⟩ := Graph.partition_around f once
  let contacts := out.map (G.neighbourCountOn f)
  let profile := normal contacts
  have len : out.length=22-m := by omega
  have capRim := (order21Certified% Erdos556External.C8OrderTwentyOne.labelled_cap)
    G f (by omega) (by omega) once rim absent
  have hitRim : (G.induced f).edgeCount=G.edgeCountIn ((List.finRange m).map f) := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced]
  rw [hitRim] at capRim
  have capOut : G.edgeCountIn out≤edgeBudget m contacts :=
    C8ExteriorProfile.counted G f (by omega) once rim longest out away
  have profileIn : profile∈catalogue (C8LongestAttachments.contactCap m) (22-m) 0 := by
    have lim (c : Nat) (mem : c∈contacts) : c≤C8LongestAttachments.contactCap m := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact C8LongestAttachments.bound G f (by omega) once rim longest absent (away v hv)
    have use := C8ExteriorProfile.profile _ contacts lim
    simpa only [contacts,List.length_map,len,profile] using use
  have rowEq : (out.map (G.degreeIn ((List.finRange m).map f))).sum=contacts.sum := by
    congr 1
    apply List.map_congr_left
    intro v _
    exact G.cycle_degree_eq_contacts f v
  have split := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append,rowEq] at split
  have score : 108≤C8RimCover.cycleCap m+total m profile := by
    have eq : total m profile=contacts.sum+edgeBudget m contacts := total_eq m contacts
    omega
  by_cases m13 : m=13
  · subst m
    have high : 69≤total 13 profile := by
      change 108≤39+total 13 profile at score
      omega
    obtain ⟨sumCap,count⟩ := C8Order22Profiles.thirteen profileIn high
    have sumSame : profile.sum=contacts.sum := (normal_perm contacts).sum_eq
    let D := selected G f out 4
    have dLarge : 6≤D.length := (chosenSize G f out 4).symm ▸ count
    have sub : D⊆out := fun _ mem=>(chosen.mp mem).1
    have onceD : D.Nodup := nd.filter _
    have fit : D.length≤out.length := onceD.length_le_of_subset sub
    have missing : C8NearCompleteExterior.deficit G out≤3 := by
      change G.edgeCountIn ((List.finRange 13).map f)≤39 at capRim
      unfold C8NearCompleteExterior.deficit
      rw [len]
      change 36-G.edgeCountIn out≤3
      omega
    have missingD := (C8NearCompleteExterior.deficit_subset G D out onceD nd sub).trans missing
    exact tooLong G f (by decide) once rim longest away
      (C8NearCompleteExterior.path3 G D onceD dLarge (by omega) missingD)
      (by decide) (by decide) (by decide) (by decide)
  by_cases m15 : m=15
  · subst m
    have high : 54≤total 15 profile := by
      change 108≤54+total 15 profile at score
      omega
    obtain ⟨sumCap,count⟩ := C8Order22Profiles.fifteen profileIn high
    have sumSame : profile.sum=contacts.sum := (normal_perm contacts).sum_eq
    let D := selected G f out 5
    have dLarge : 5≤D.length := (chosenSize G f out 5).symm ▸ count
    have sub : D⊆out := fun _ mem=>(chosen.mp mem).1
    have onceD : D.Nodup := nd.filter _
    have missing : C8NearCompleteExterior.deficit G out≤2 := by
      change G.edgeCountIn ((List.finRange 15).map f)≤54 at capRim
      unfold C8NearCompleteExterior.deficit
      rw [len]
      change 21-G.edgeCountIn out≤2
      omega
    have missingD := (C8NearCompleteExterior.deficit_subset G D out onceD nd sub).trans missing
    exact tooLong G f (by decide) once rim longest away
      (C8NearCompleteExterior.path2 G D onceD dLarge missingD)
      (by decide) (by decide) (by decide) (by decide)
  have isOrdinary : m=14 ∨ 16≤m := by omega
  have upper := C8Order22Profiles.ordinary isOrdinary (by omega) profileIn
  omega

def TriangleBranch : Prop :=
  ∀ n (G : Graph n),23≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8

theorem ramsey_from_triangle23 (triangle : TriangleBranch) : RamseyProperty 8 29 := by
  apply C8LastPentagon.ramsey_from_triangle
  intro n G lo hi linked floor dense has
  by_cases case22 : n=22
  · subst n
    exact contains G linked (by omega)
  exact triangle n G (by omega) hi linked floor dense has

#print axioms contains
#print axioms ramsey_from_triangle23
end Erdos556External.C8OrderTwentyTwo
