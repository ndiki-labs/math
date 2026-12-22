module
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.Even47GraphCaps
import all Erdos556External.EvenPaidSeparator
import all TeamC28Profile
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.BipartiteJacksonCovering
import all Erdos556External.BipartiteBalancedGRSFinal

/-! Christian Hissibini, private. The finite even recurrence recruits a
genuine triangle and the scheduled connectivity in a minimal induced subgraph of
one colour. All orders used in the cut check are actual shore sizes,
before applying the numerical padding theorem. -/
namespace Erdos556External.TeamC28Core

open Erdos556 RamseyC9 SimpleGraph Even47Numerics Even47GraphCaps
open Erdos556.OddWindows
open TeamC28Profile (Payment)
open scoped Classical BigOperators
set_option autoImplicit false

private theorem small_actual {N k : Nat} (large : 3≤k)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*k) colour)
    (xs : List (Fin N)) (distinct : xs.Nodup) (small : xs.length≤base k) :
    (colourGraph colour sym c).edgeCountIn xs≤smallCap k xs.length := by
  let G := colourGraph colour sym c
  let label : Fin xs.length → Fin N := fun i=>xs[i.val]
  have injective : Function.Injective label := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  have avoid : ¬ExteriorBlockReduction.ContainsExact (G.induced label) (2*k) := by
    intro cycle
    obtain ⟨vertices,nd,edges⟩ := ExteriorBlockReduction.exact_cycle_of_induced G label injective cycle
    exact absence ⟨vertices,nd,c,fun i=>(edges i).2⟩
  have cap := small_bound (G.induced label) large small avoid
  have listed : (List.finRange xs.length).map label=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  rwa [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,listed] at cap

structure Core {k : Nat} {paid : Payment} (colour : Erdos556.EdgeColouring (order k)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (profile : TeamC28Profile.Profile k paid) where
  vertices : List (Fin (order k))
  distinct : vertices.Nodup
  lower : base k<vertices.length
  upper : vertices.length≤order k
  regular : vertices.length≠55
  avoids : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 28
  above : profile.cap vertices.length<(colourGraph colour sym c).edgeCountIn vertices
  proper : ∀ xs : List (Fin (order k)),xs.Nodup → xs.length<vertices.length →
    (colourGraph colour sym c).edgeCountIn xs≤profile.cap xs.length
  degree : ∀ x∈vertices,profile.degree vertices.length≤(colourGraph colour sym c).degreeIn vertices x

def Core.graph {k : Nat} {paid : Payment} {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC28Profile.Profile k paid} (K : Core colour sym c profile) :
    SimpleGraph {v : Fin (order k) // v∈K.vertices} :=
  (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈K.vertices}

def CutEngine (paid : Payment) : Prop :=
  ∀ {k : Nat} {colour : Erdos556.EdgeColouring (order k)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {profile : TeamC28Profile.Profile k paid} (K : Core colour sym c profile)
    (G : Graph (order k)) (A S B : List (Fin (order k))),
    (G=colourGraph colour sym c) → (A++S++B).Perm K.vertices →
    (∀ D : Set {v : Fin (order k) // v∈K.vertices}, D.ncard<S.length → (K.graph.induce Dᶜ).Connected) →
    (A++S++B).Nodup →
    (∀ x∈A,∀ y∈B,¬G.Adj x y) →
    ∀ {f : Nat→Nat} {s d : Nat},
      (∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x) →
      G.edgeCountIn (A++S)≤f (A++S).length →
      G.edgeCountIn (S++B)≤f (S++B).length →
      G.edgeCountIn A≤f A.length →
      G.edgeCountIn B≤f B.length →
      ¬ExteriorBlockReduction.ContainsExact G 28 →
      paid f s d S.length (A++S).length (S++B).length →
      G.edgeCountIn (A++S++B)≤f s

private theorem Core.no_partition {k : Nat} {paid : Payment} (cut : CutEngine paid)
    {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC28Profile.Profile k paid} (K : Core colour sym c profile)
    (S A B : List (Fin (order k))) (few : S.length<profile.links K.vertices.length)
    (earlier : ∀ D : Set {v : Fin (order k) // v∈K.vertices}, D.ncard<S.length → (K.graph.induce Dᶜ).Connected)
    (cover : (A++S++B).Perm K.vertices) (first : A≠[]) (last : B≠[])
    (noCross : ∀ x∈A,∀ y∈B,¬(colourGraph colour sym c).Adj x y) :
    False := by
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil B last
  have dx := K.degree x (cover.subset (List.mem_append_left B (List.mem_append_left S hx)))
  have dy := K.degree y (cover.subset (List.mem_append_right (A++S) hy))
  have left := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices A S B cover noCross x hx dx
  have rotate : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
  have swap : (B++S).Perm (S++B) := List.perm_append_comm
  have exchanged : (B++S++A).Perm (A++S++B) := by
    simpa only [List.append_assoc] using rotate.trans (swap.append_left A)
  have right := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices B S A
    (exchanged.trans cover) (fun a ha b hb edge=>noCross b hb a ha (G.symmetric edge)) y hy dy
  change profile.degree s+1≤A.length+S.length at left
  change profile.degree s+1≤B.length+S.length at right
  have mass := cover.length_eq
  simp only [List.length_append] at mass
  have aPos := List.length_pos_iff.mpr first
  have bPos := List.length_pos_iff.mpr last
  have nd := cover.nodup_iff.mpr K.distinct
  have reassoc : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using nd
  have aCap := K.proper (A++S) (List.nodup_append.mp nd).1
    (by rw [List.length_append];omega)
  have bCap := K.proper (S++B) (List.nodup_append.mp reassoc).2.1
    (by rw [List.length_append];omega)
  have limit := profile.cut s S.length (A.length+S.length) (S.length+B.length)
    K.lower K.upper K.regular (by omega) (by omega) (by omega) (by omega)
  have cert : paid profile.cap s (profile.degree s) S.length
      (A++S).length (S++B).length := by simpa only [List.length_append] using limit
  have localDegree (x : Fin (order k)) (mem : x∈A++S++B) :
      profile.degree s≤G.degreeIn (A++S++B) x := by
    have known := K.degree x (cover.subset mem)
    have credit : G.degreeIn (A++S++B) x=G.degreeIn K.vertices x := cover.countP_eq _
    rw [credit]
    exact known
  have rawA := K.proper A (List.nodup_append.mp (List.nodup_append.mp nd).1).1 (by omega)
  have rawB := K.proper B (List.nodup_append.mp nd).2.1 (by omega)
  have graphBound := cut K G A S B rfl cover earlier nd noCross localDegree aCap bCap rawA rawB K.avoids cert
  rw [G.edgeCountIn_perm cover] at graphBound
  exact (not_lt_of_ge graphBound) K.above

theorem Core.connected_after_deletion {k : Nat} {paid : Payment} (large : 14≤k)
    (cut : CutEngine paid)
    {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC28Profile.Profile k paid} (K : Core colour sym c profile) :
    ∀ D : Set {v : Fin (order k) // v∈K.vertices},D.ncard<profile.links K.vertices.length → (K.graph.induce Dᶜ).Connected := by
  intro D few
  let V := {v : Fin (order k) // v∈K.vertices}
  have limit (t : Nat) (small : t<profile.links K.vertices.length) :
      ∀ Q : Set V,Q.ncard=t → (K.graph.induce Qᶜ).Connected := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro Q exactSize
      apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
        (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)) K.vertices K.distinct (k:=t+1)
        (by have upper := profile.linksBound K.vertices.length K.lower K.upper K.regular
            have h := K.lower
            unfold base at h
            omega)
      · intro S A B short cover first last noCross
        exact Core.no_partition cut K S A B (by omega)
          (fun W smaller=>ih W.ncard (by omega) (by omega) W rfl) cover first last noCross
      omega
  exact limit D.ncard few D rfl

theorem Core.cycle_to_colour {k : Nat} {paid : Payment}
    {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC28Profile.Profile k paid} (K : Core colour sym c profile)
    (witness : (ActualOddBase.labelled K.graph).HasCycleLength (2*k)) :
    MonochromaticCycle (2*k) colour := by
  obtain ⟨cycle,distinct,rim⟩ := witness
  let V := {v : Fin (order k) // v∈K.vertices}
  let actual : Fin (2*k) → Fin (order k) := fun i=>((Fintype.equivFin V).symm (cycle i)).val
  refine ⟨actual,?_,c,fun i=>(rim i).2⟩
  intro i j same
  exact distinct ((Fintype.equivFin V).symm.injective (Subtype.ext same))

def GraphCap (n cap : Nat) : Prop :=
  ∀ H : RamseyC9.Graph n, ¬ ExteriorBlockReduction.ContainsExact H 28 → H.edgeCount≤cap

private theorem exceptional_actual {N n cap : Nat} (G : RamseyC9.Graph N)
    (xs : List (Fin N)) (distinct : xs.Nodup) (size : xs.length=n)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 28) (hard : GraphCap n cap) :
    G.edgeCountIn xs≤cap := by
  let label : Fin xs.length → Fin N := fun i=>xs[i.val]
  have injective : Function.Injective label := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  have noCycle : ¬ExteriorBlockReduction.ContainsExact (G.induced label) 28 := by
    intro cycle
    exact avoid (ExteriorBlockReduction.exact_cycle_of_induced G label injective cycle)
  have capped : GraphCap xs.length cap := by
    rw [size]
    exact hard
  have listed : (List.finRange xs.length).map label=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have bound := capped (G.induced label) noCycle
  rwa [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,listed] at bound

theorem recruit {k : Nat} {paid : Payment} (exactK : k=14) (cap54 : GraphCap 54 715)
    (cap55 : GraphCap 55 730) (profile : TeamC28Profile.Profile k paid)
    (colour : Erdos556.EdgeColouring (order k)) (sym : ∀ x y,colour x y=colour y x)
    (absence : ¬MonochromaticCycle (2*k) colour) :
    ∃ c : Fin 3,∃ K : Core colour sym c profile,
      ∃ triangle : Path K.graph.Adj 3,K.graph.Adj (triangle.vertex 2) (triangle.vertex 0) := by
  classical
  let G := fun c : Fin 3=>colourGraph colour sym c
  let N := order k
  have partition := DominantColourDensity.actual_edge_partition colour sym
  change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=N*(N-1) at partition
  have terminal := profile.terminal
  unfold pairs at terminal
  have dominant : ∃ c,profile.cap N<(G c).edgeCount := by
    by_cases zero : profile.cap N<(G 0).edgeCount
    · exact ⟨0,zero⟩
    by_cases one : profile.cap N<(G 1).edgeCount
    · exact ⟨1,one⟩
    exact ⟨2,by change 3*profile.cap N<N*(N-1)/2 at terminal;omega⟩
  obtain ⟨c,density⟩ := dominant
  let P (s : Nat) := ∃ xs : List (Fin N),xs.Nodup ∧ xs.length=s ∧ profile.cap s<(G c).edgeCountIn xs
  have possible : ∃ s,P s := by
    refine ⟨N,List.finRange N,List.nodup_finRange N,List.length_finRange,?_⟩
    rwa [Graph.edgeCountIn_finRange]
  let s := Nat.find possible
  obtain ⟨xs,nd,size,above⟩ := Nat.find_spec possible
  change xs.length=s at size
  change profile.cap s<(G c).edgeCountIn xs at above
  have proper (ys : List (Fin N)) (distinct : ys.Nodup) (shorter : ys.length<s) :
      (G c).edgeCountIn ys≤profile.cap ys.length := by
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min possible shorter ⟨ys,distinct,rfl,excess⟩
  have no28 : ¬ExteriorBlockReduction.ContainsExact (G c) 28 := by
    rintro ⟨vertices,distinct,edges⟩
    have found : MonochromaticCycle 28 colour := ⟨vertices,distinct,c,fun i=>(edges i).2⟩
    have target : 2*k=28 := by omega
    exact absence (target.symm ▸ found)
  have lower : base k<s := by
    apply Nat.lt_of_not_ge
    intro small
    by_cases exceptional : s=54
    · have bound := exceptional_actual (G c) xs nd (size.trans exceptional) no28 cap54
      rw [exceptional,profile.exceptional54] at above
      exact (not_lt_of_ge bound) above
    have bound := small_actual (by omega) colour sym c absence xs nd (by omega)
    exact (not_lt_of_ge (bound.trans (profile.small xs.length (by omega) (by omega))))
      (by simpa only [size] using above)
  have upper : s≤N := by
    have count := nd.length_le_of_subset (show xs⊆List.finRange N from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using count
  have regular : s≠55 := by
    intro exceptional
    have bound := exceptional_actual (G c) xs nd (size.trans exceptional) no28 cap55
    rw [exceptional,profile.exceptional55] at above
    exact (not_lt_of_ge bound) above
  have degree (x : Fin N) (hx : x∈xs) : profile.degree s≤(G c).degreeIn xs x := by
    have erase : (xs.erase x).length=s-1 := by rw [List.length_erase_of_mem hx,size]
    have old := proper (xs.erase x) (nd.erase x) (by omega)
    rw [erase] at old
    have step := profile.step s lower upper regular
    have count := (G c).edgeCountIn_erase hx
    omega
  let K : Core colour sym c profile :=
    ⟨xs,nd,by omega,by omega,by simpa only [size] using regular,no28,by simpa only [size] using above,by simpa only [size] using proper,
      by simpa only [size] using degree⟩
  refine ⟨c,K,?_⟩
  by_contra! noTriangle
  have positive : 0<k-2 := by omega
  have pathBudget : EvenTriangleCutBudget.EvenPathBudget.{0} (k-2) := by
    intro V _ _ H _ side split forbidden
    exact BipartiteGRSReduction.from_degree_steps positive
      (BipartiteJacksonConsumer.unbalanced_step positive BipartiteJacksonCovering.covering_cycles)
      (BipartiteBalancedGRSFinal.balanced_step (k-2)) H side split forbidden
  have bound := triangle_bound K.graph (by omega : 2≤k) pathBudget noTriangle
    (fun cycle=>absence (K.cycle_to_colour cycle))
  have exactEdges : K.graph.edgeFinset.card=(G c).edgeCountIn K.vertices := by
    calc
      _ = Nat.card K.graph.edgeSet := by rw [Nat.card_eq_fintype_card,card_edgeSet]
      _ = Nat.card ((InitialCoreConnectivity.actualGraph (G c)).induce {v | v∈K.vertices}).edgeSet := rfl
      _ = ((InitialCoreConnectivity.actualGraph (G c)).induce {v | v∈K.vertices}).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card,card_edgeSet]
      _ = _ := ActualFamilyEdgeCount.eq_edgeCountIn (G c) K.vertices K.distinct
  rw [ActualCoreComponents.family_order K.vertices K.distinct,exactEdges] at bound
  exact (not_lt_of_ge (bound.trans (profile.triangle K.vertices.length K.lower K.upper K.regular))) K.above

#print axioms Core.connected_after_deletion
#print axioms recruit

end Erdos556External.TeamC28Core
