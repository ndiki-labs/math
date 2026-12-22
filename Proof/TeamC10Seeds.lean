module
public meta import Lean.PrivateName
import all TeamSmallEvenSeeds
import all TeamC36SeedPrelude
import all TeamC72Trim
import all C13BrandtBalancedRemainder
import all RamseyC9.LongCycleSaturation
import all C13HamiltonianPairRemainder
import all C13ChordCover
import all RamseyC9.BrandtNine
import all C12RimSplice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

/-! Circumference bound for the two exceptional orders of C10. -/
namespace Erdos556External.TeamC10SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

export TeamC36SeedPrelude (NearQuarter BoolBipartite exists_terminal_induced)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 9) :
    2 * B.edgeCount ≤ 9 * (s - 1) := by
  have sum := B.degree_sum (List.finRange s)
  rw [B.edgeCountIn_finRange] at sum
  have sumBound : ∀ names : List (Fin s),
      (names.map (B.degreeIn (List.finRange s))).sum ≤ names.length * (s - 1) := by
    intro names
    induction names with
    | nil => simp
    | cons v tail ih =>
      have member : v ∈ List.finRange s := by simp
      have deg := B.degreeIn_le_pred_length member
      rw [List.length_finRange] at deg
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add ih deg
  have bounded := sumBound (List.finRange s)
  rw [List.length_finRange] at bounded
  exact (show 2 * B.edgeCount ≤ s * (s - 1) by omega).trans
    (Nat.mul_le_mul_right (s - 1) small)

theorem connected_block_bound {s : Nat} (B : Graph s) (connected : B.IsTwoConnected)
    (avoidLong : ¬ B.HasCycleAtLeast 10) : 2 * B.edgeCount ≤ 9 * (s - 1) := by
  by_cases small : s ≤ 9
  · exact small_block B small
  · have large : 10 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 5) B (by decide) large connected avoidLong
    have first : Nat.choose 6 2 = 15 := by decide
    have second : Nat.choose 8 2 = 28 := by decide
    rw [first, second, show s - 5 - 1 = s - 6 by omega,
      show s - 2 * 5 + 2 = s - 8 by omega] at cap
    change B.edgeCount ≤ max (15 + 4 * (s - 6)) (28 + 2 * (s - 8)) at cap
    by_cases ordering : 15 + 4 * (s - 6) ≤ 28 + 2 * (s - 8)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 9 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 10 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (TeamC36SeedPrelude.circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

#print axioms long_cycle
end Erdos556External.TeamC10SeedPrelude


/-! Private Erdős #556 collaboration under Christian Hissibini. Find an
actual 5×5 cut with at most 3 missing edges and close the path of
length 9 on a retained edge. No approximation to the bipartition or
the induced graph enters the proof. -/
namespace Erdos556External.TeamC10Bipartite

open RamseyC9 ExteriorBlockReduction C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private theorem rooted_subset {n k : Nat} (S : Finset (Fin n)) (x : Fin n) (xIn : x∈S)
    (enough : k+1≤S.card) :
    ∃ A : Fin (k+1) ↪ Fin n,A 0=x ∧ (∀ i,A i∈S) := by
  classical
  have count : (S.erase x).card+1=S.card := Finset.card_erase_add_one xIn
  obtain ⟨tail,sub,size⟩ := Finset.exists_subset_card_eq (s:=S.erase x) (n:=k) (by omega)
  have exactly : Fintype.card (↥(tail : Set (Fin n)))=k := (Fintype.card_coe tail).trans size
  let e : Fin k ≃ ↥(tail : Set (Fin n)) :=
    (finCongr exactly.symm).trans (Fintype.equivFin _).symm
  let label : Fin (k+1)→Fin n := Fin.cases x (fun j=>(e j).val)
  have survive (j : Fin k) : (e j).val∈S.erase x := sub (e j).property
  have inject : Function.Injective label := by
    intro u v eq
    induction u using Fin.cases <;> induction v using Fin.cases
    · rfl
    · rename_i j
      have h : x=(e j).val := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h.symm).elim
    · rename_i j
      have h : (e j).val=x := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h).elim
    rename_i i j
    exact congrArg Fin.succ (e.injective (Subtype.ext eq))
  refine ⟨⟨label,inject⟩,rfl,?_⟩
  intro i
  induction i using Fin.cases with
  | zero => exact xIn
  | succ j => exact Finset.mem_of_mem_erase (survive j)

private theorem side_capacity {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (c : Bool)
    (long : G.HasCycleAtLeast 11) : 5≤(side part c).card := by
  classical
  obtain ⟨len,lower,cycle,injective,rim⟩ := long
  let e (i : Fin 5) : Fin len := ⟨2*i.val,by have := i.isLt;omega⟩
  let o (i : Fin 5) : Fin len := ⟨2*i.val+1,by have := i.isLt;omega⟩
  have pair (i : Fin 5) : G.Adj (cycle (e i)) (cycle (o i)) := by
    have shift : cycleStep (e i) 1=o i := by
      apply Fin.ext
      change (2*i.val+1)%len=2*i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
    simpa only [shift] using rim (e i)
  let chosen (i : Fin 5) := if part (cycle (e i))=c then e i else o i
  let pick (i : Fin 5) := cycle (chosen i)
  have place (i : Fin 5) : part (pick i)=c := by
    unfold pick chosen
    split
    · assumption
    · rename_i wrong
      have opposite := proper _ _ (pair i)
      cases atEven : part (cycle (e i)) <;>
        cases atOdd : part (cycle (o i)) <;> cases c <;> simp_all
  have oneToOne : Function.Injective pick := by
    intro i j same
    have hit := congrArg Fin.val (injective same)
    unfold chosen at hit
    split at hit <;> split at hit <;> apply Fin.ext <;>
      dsimp only [e,o] at hit <;> omega
  have subset : (Finset.univ.image pick : Finset (Fin n))⊆side part c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (member part c _).mpr (place i)
  have count := Finset.card_le_card subset
  rwa [Finset.card_image_of_injective _ oneToOne,Finset.card_univ,Fintype.card_fin] at count

private noncomputable def boolean {n : Nat} (G : Graph n) : RamseyC12.Graph n := by
  classical
  refine ⟨fun x y=>decide (G.Adj x y),?_,?_⟩
  · intro x y
    by_cases edge : G.Adj x y
    · simp [edge,G.symmetric edge]
    · have reverse : ¬ G.Adj y x := fun h=>edge (G.symmetric h)
      simp [edge,reverse]
  · intro x
    simp [G.loopless x]

private theorem cycle_of_rectangle {n : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (xCount : X.card=5) (yCount : Y.card=5) (separate : Disjoint X Y)
    (budget : (TeamC72Trim.missing (boolean G).adj X Y).card+2≤5) :
    ContainsExact G 10 := by
  classical
  let H := boolean G
  change (TeamC72Trim.missing H.adj X Y).card+2≤5 at budget
  have present : ∃ x∈X,∃ y∈Y,G.Adj x y := by
    by_contra! none
    have allMissing : TeamC72Trim.missing H.adj X Y = X ×ˢ Y := by
      ext p
      simp only [TeamC72Trim.missing, Finset.mem_filter]
      constructor
      · exact And.left
      · intro cross
        obtain ⟨left,right⟩ := Finset.mem_product.mp cross
        have absent := none p.1 left p.2 right
        exact ⟨cross,by change decide (G.Adj p.1 p.2)=false; exact decide_eq_false absent⟩
    change (TeamC72Trim.missing H.adj X Y).card+2≤5 at budget
    rw [allMissing,Finset.card_product,xCount,yCount] at budget
    omega
  obtain ⟨x,hx,y,hy,edge⟩ := present
  obtain ⟨A,firstA,inX⟩ :=
    rooted_subset
      (k:=4) X x hx (by omega)
  obtain ⟨B,firstB,inY⟩ :=
    rooted_subset
      (k:=4) Y y hy (by omega)
  have outside : Disjoint (Set.range A) (Set.range B) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,same⟩
    exact Finset.disjoint_left.mp separate (inX i) (same ▸ inY j)
  let relabel : (Fin 5 × Fin 5) ↪ (Fin n × Fin n) :=
    ⟨fun xy=>(A xy.1,B xy.2),by
      intro p q hit
      exact Prod.ext (A.injective (congrArg Prod.fst hit)) (B.injective (congrArg Prod.snd hit))⟩
  have included : (C13BrandtPrescribedBipartite.absent H A B).map relabel ⊆
      TeamC72Trim.missing H.adj X Y := by
    intro p hp
    obtain ⟨⟨i,j⟩,missing,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨inX i,inY j⟩,(Finset.mem_filter.mp missing).2⟩
  have enough := Finset.card_le_card included
  rw [Finset.card_map] at enough
  obtain ⟨Q⟩ := C13BrandtPrescribedBipartite.from_zero H A B outside (by omega)
  have start : Q.vertex 0=x := Q.first.trans firstA
  have finish : Q.vertex (Fin.last 9)=y := Q.last.trans firstB
  let path : G.SimplePath 9 x y :=
    ⟨Q.vertex,Q.injective,start,finish,fun i=>of_decide_eq_true (Q.consecutive i)⟩
  exact ⟨path.vertex,path.injective,G.cycle_embedding_of_closed_path path (G.symmetric edge)⟩

theorem bipartite {n : Nat} (G : Graph n) (lower : 11≤n)
    (dense : TeamC10SeedPrelude.NearQuarter 0 G) (split : TeamC10SeedPrelude.BoolBipartite G)
    (long : G.HasCycleAtLeast 11) : ContainsExact G 10 := by
  classical
  obtain ⟨part,proper⟩ := split
  let A := side part false
  let B := side part true
  let H := boolean G
  have counts : (TeamC72Trim.missing H.adj A B).card =
      ∑ x∈A,(defects G part false x).card := by
    unfold TeamC72Trim.missing
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.sum_filter]
    have row : B.filter (fun y=>H.adj x y=false) = defects G part false x := by
      ext y
      simp [B,H,boolean,defects_spec]
    rw [row]
  have ledger := oriented G part proper false
  change G.edgeCount+(∑ x∈A,(defects G part false x).card)=A.card*B.card at ledger
  rw [←counts] at ledger
  have size : A.card+B.card=n := size_sum part false
  have deficit := TeamC72Trim.deficit (n:=n) (e:=G.edgeCount)
    (by omega) size (by omega) (by simpa [TeamC10SeedPrelude.NearQuarter] using dense)
  have left : 5≤A.card := side_capacity G part proper false long
  have right : 5≤B.card := side_capacity G part proper true long
  obtain ⟨X,subX,Y,subY,xCount,yCount,window⟩ :=
    TeamC72Trim.trim H.adj A B 5 (by decide) left right (by omega)
  have disjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    exact Bool.false_ne_true (((member part false _).mp (subX hx)).symm.trans
      ((member part true _).mp (subY hy)))
  exact cycle_of_rectangle G X Y xCount yCount disjoint window

#print axioms bipartite

end Erdos556External.TeamC10Bipartite

/-! The density part of C13HamiltonianPairRemainder works from order five. -/
namespace Erdos556External.TeamC10Remainder

open RamseyC12 C12RostaFrame C12ShortCircumference
open C13HamiltonianBipartiteRemainder
open C13BipartiteDefects (side member)
open C13HamiltonianPredecessors (Two)
set_option autoImplicit false

macro "pairFactTen%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

private theorem points {n : Nat} (G : Graph n) (room : 2≤n) (P : Two G) :
    (List.finRange n).Perm ([P.first,P.second]++(List.finRange (n-2)).map P.retained.vertices) :=
  (pairFactTen% Erdos556External.C13HamiltonianOutsidePair.range_plus_two) G P.retained
    (by omega) P.first P.second P.different P.freshFirst P.freshSecond

private theorem outside_degree {n : Nat} (G : Graph n) (room : 2≤n) (P : Two G)
    (x : Fin n) (which : x=P.first ∨ x=P.second) :
    (relation G).degreeIn (List.finRange n) x=
      1+(relation G).degreeIn ((List.finRange (n-2)).map P.retained.vertices) x := by
  classical
  let H := relation G
  have permutation := (points G room P).countP_eq (fun t=>decide (H.Adj x t))
  change H.degreeIn (List.finRange n) x=
    H.degreeIn ([P.first,P.second]++(List.finRange (n-2)).map P.retained.vertices) x at permutation
  have small : H.degreeIn [P.first,P.second] x=1 := by
    rcases which with eq|eq
    · rw [eq]
      have e : H.Adj P.first P.second := P.edge
      simp [RamseyC9.Graph.degreeIn,H.loopless,e]
    rw [eq]
    have e : H.Adj P.second P.first := H.symmetric P.edge
    simp [RamseyC9.Graph.degreeIn,H.loopless,e]
  rw [permutation,H.degreeIn_append,small]

theorem density {n : Nat} (G : Graph n) (room : 5≤n) (P : Two G)
    (avoidPrevious : ¬G.ContainsCycle (n-1)) (odd : ¬(relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) :
    (n-2-1)*(n-2-1)+4<4*(G.induced P.retained.vertices P.retained.vertices.injective).edgeCount := by
  classical
  let H := relation G
  let T := (List.finRange (n-2)).map P.retained.vertices
  let J := G.induced P.retained.vertices P.retained.vertices.injective
  have sumCap := C13HamiltonianOutsidePair.cap G P.retained (m:=n-2) (by omega) (by omega)
    P.first P.second P.different P.freshFirst P.freshSecond P.edge
    (by rwa [show n-2+1=n-1 by omega]) odd
  have paid := H.edgeCountIn_perm (points G (by omega) P)
  rw [H.edgeCountIn_finRange,H.edgeCountIn_append,edge_count G] at paid
  have front : H.edgeCountIn [P.first,P.second]=1 := by
    have edge : H.Adj P.first P.second := P.edge
    simp [RamseyC9.Graph.edgeCountIn,RamseyC9.Graph.degreeIn,edge]
  have inner := H.edgeCountIn_induced P.retained.vertices (List.finRange (n-2))
  rw [RamseyC9.Graph.edgeCountIn_finRange] at inner
  have eqGraph : H.induced P.retained.vertices=relation J := by
    cases G
    rfl
  rw [eqGraph,edge_count J] at inner
  change G.edgeCount=H.edgeCountIn [P.first,P.second]+H.edgeCountIn T+
    (H.degreeIn T P.first+H.degreeIn T P.second+0) at paid
  rw [front,←inner] at paid
  have first := outside_degree G (by omega) P P.first (Or.inl rfl)
  have second := outside_degree G (by omega) P P.second (Or.inr rfl)
  change H.degreeIn (List.finRange n) P.first=1+H.degreeIn T P.first at first
  change H.degreeIn (List.finRange n) P.second=1+H.degreeIn T P.second at second
  change H.degreeIn (List.finRange n) P.first+H.degreeIn (List.finRange n) P.second≤n-1 at sumCap
  have identity : (n-1)*(n-1)=(n-2-1)*(n-2-1)+4*(n-2) := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤n by omega)
    have first : 3+q-1=q+2 := by omega
    have second : 3+q-2=q+1 := by omega
    rw [first,second,show q+1-1=q by omega]
    ring
  rw [identity] at dense
  change (n-2-1)*(n-2-1)+4<4*J.edgeCount
  omega


#print axioms density
end Erdos556External.TeamC10Remainder


/-! Private Erdős #556 collaboration under Christian Hissibini.
Reuse both HFS predecessor constructions and the dense bipartite
closure. Only the odd Hamiltonian boundary at order 11 is assumed. -/
namespace Erdos556External.TeamC10Hamiltonian

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "brandtDescentFactTen%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))
macro "teamBipartiteFactTen%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamC10Seeds name.getId))

def Base11 : Prop :=
  ∀ G : Graph 11, ¬ (relation G).Bipartite →
    10*10+4 < 4*G.edgeCount → G.ContainsCycle 11 → G.ContainsCycle 10

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle 10) : G.ContainsCycle 10 := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

private theorem dense_spanning_bipartite {n : Nat} (G : Graph n)
    (large : 11≤n) (_limit : n≤19) (bip : (relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) (full : G.ContainsCycle n) :
    G.ContainsCycle 10 := by
  have density : TeamC10SeedPrelude.NearQuarter 0 (relation G) := by
    unfold TeamC10SeedPrelude.NearQuarter
    simpa [edge_count G] using dense
  obtain ⟨cycle,distinct,rim⟩ := (C12RimSplice.exact_iff G).mpr full
  have internal : (relation G).HasCycleAtLeast 11 := ⟨n,large,cycle,distinct,rim⟩
  exact (C12RimSplice.exact_iff G).mp
    (TeamC10Bipartite.bipartite (relation G) large density bip internal)

theorem on_boolean (base : Base11) :
    ∀ {n : Nat} (G : Graph n), 11≤n → n≤19 →
    ¬ (relation G).Bipartite → (n-1)*(n-1)+4<4*G.edgeCount →
    G.ContainsCycle n → G.ContainsCycle 10 := by
  classical
  intro n G large limit odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=11
    · subst n
      exact base G odd dense hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := SmallEvenOneOutside.cap 8 G R (by omega : n=(n-1)+1)
        (by omega) a outside avoid
      have payment := (brandtDescentFactTen% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        Order144Arithmetic.preserve_after_low_degree_deletion
          (n:=n-1) (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · exact avoid (transport G R.vertices
          (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) (by omega) bip remDense hJ))
    obtain ⟨P⟩ := SmallEvenPredecessors.two G (by omega) hamiltonian found dense
    by_cases n74 : n=12
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle 10 from (show n-2=10 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := TeamC10Remainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · exact avoid (transport G P.retained.vertices
        (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) (by omega) bip remDense hJ))

theorem hamiltonian (base : Base11) {n : Nat} (G : RamseyC9.Graph n)
    (large : 11≤n) (limit : n≤19) (density : TeamC10SeedPrelude.NearQuarter 0 G)
    (nonbip : ¬TeamC10SeedPrelude.BoolBipartite G) (full : ExteriorBlockReduction.ContainsExact G n) :
    ExteriorBlockReduction.ContainsExact G 10 := by
  classical
  let H := (teamBipartiteFactTen% Erdos556External.TeamC10Bipartite.boolean) G
  have same : relation H=G := by
    dsimp only [H,C12ShortCircumference.relation]
    cases G
    congr 1
    funext x y
    apply propext
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have fullH : H.ContainsCycle n := (C12RimSplice.exact_iff H).mp (same.symm ▸ full)
  have odd : ¬(relation H).Bipartite := by
    rw [same]
    exact nonbip
  have denseH : (n-1)*(n-1)+4<4*H.edgeCount := by
    rw [←edge_count H,same]
    simpa [TeamC10SeedPrelude.NearQuarter] using density
  exact same ▸ (C12RimSplice.exact_iff H).mpr
    (on_boolean base H large limit odd denseH fullH)

#print axioms on_boolean
#print axioms hamiltonian
end Erdos556External.TeamC10Hamiltonian


/-! Christian Hissibini, private. The only finite search is on
chords of a labelled Hamiltonian eleven-cycle. All forbidden
single chords and pairs come with a ten-vertex cycle. -/
namespace Erdos556External.TeamC10BaseCertificate

open RamseyC9 ExteriorBlockReduction C13ChordCover
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Edge := Fin 11×Fin 11
abbrev Chord := Fin 33

def ordered (x y : Fin 11) : Edge := if x≤y then (x,y) else (y,x)

def onRim (e : Edge) : Bool :=
  decide (cycleStep e.1 1=e.2 ∨ cycleStep e.2 1=e.1)

def jumpTwo (e : Edge) : Bool :=
  decide (cycleStep e.1 2=e.2 ∨ cycleStep e.2 2=e.1)

structure Witness where
  usingChords : List Chord
  route : Fin 10→Fin 11

def allowedEdge (anchor : Edge) (chord : Chord→Edge) (options : List Chord) (e : Edge) : Bool :=
  onRim e || decide (e=anchor) || options.any (fun i=>decide (e=chord i))

def routeValid (anchor : Edge) (chord : Chord→Edge) (W : Witness) : Bool :=
  decide (∀ i j,W.route i=W.route j → i=j) &&
    decide (∀ i,allowedEdge anchor chord W.usingChords (ordered (W.route i) (W.route (Erdos556.next i))))

def banned (rows : List Witness) (i : Chord) : Bool :=
  rows.any (fun row=>decide (row.usingChords=[i]))

def conflict (rows : List Witness) (i j : Chord) : Bool :=
  rows.any (fun row=>decide (row.usingChords=[i,j] ∨ row.usingChords=[j,i]))

theorem witness (G : Graph 11) (anchor : Edge) (chord : Chord→Edge)
    (rim : ∀ i,G.Adj i (cycleStep i 1)) (anchorColour : G.Adj anchor.1 anchor.2)
    (W : Witness) (valid : routeValid anchor chord W)
    (actual : ∀ i∈W.usingChords,G.Adj (chord i).1 (chord i).2) :
    ContainsExact G 10 := by
  have unroll (x y : Fin 11) : G.Adj (ordered x y).1 (ordered x y).2 → G.Adj x y := by
    intro edge
    by_cases xy : x≤y
    · simpa [ordered,xy] using edge
    exact G.symmetric (by simpa [ordered,xy] using edge)
  have graphEdge (e : Edge) (member : allowedEdge anchor chord W.usingChords e) : G.Adj e.1 e.2 := by
    simp only [allowedEdge,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at member
    rcases member with (here|same)|⟨i,hi,eq⟩
    · have inside := of_decide_eq_true here
      rcases inside with e1|e2
      · rw [←e1]
        exact rim _
      rw [←e2]
      exact G.symmetric (rim _)
    · exact same.symm ▸ anchorColour
    exact eq.symm ▸ actual i hi
  have full : decide (∀ i j,W.route i=W.route j → i=j)=true ∧
      decide (∀ i,allowedEdge anchor chord W.usingChords (ordered (W.route i) (W.route (Erdos556.next i))))=true := by
    simpa only [routeValid,Bool.and_eq_true] using valid
  have observed := of_decide_eq_true full.2
  have once : ∀ i j,W.route i=W.route j → i=j := of_decide_eq_true full.1
  exact ⟨W.route,once,fun i=>unroll _ _ (graphEdge _ (observed i))⟩

theorem rules_out (G : Graph 11) (anchor : Edge) (chord : Chord→Edge)
    (rim : ∀ i,G.Adj i (cycleStep i 1)) (anchorColour : G.Adj anchor.1 anchor.2)
    (absent : ¬ContainsExact G 10) (rows : List Witness)
    (checkedRows : rows.all (routeValid anchor chord)) :
    (∀ i,banned rows i → ¬G.Adj (chord i).1 (chord i).2) ∧
    (∀ i j,G.Adj (chord i).1 (chord i).2 → G.Adj (chord j).1 (chord j).2 → conflict rows i j=false) := by
  have valid : ∀ W∈rows,routeValid anchor chord W := List.all_eq_true.mp checkedRows
  refine ⟨?_,?_⟩
  · intro i bad edge
    obtain ⟨W,mem,using_⟩ := List.any_eq_true.mp bad
    have eq : W.usingChords=[i] := of_decide_eq_true using_
    exact absent (witness G anchor chord rim anchorColour W (valid W mem) (by
      intro j hj
      rw [eq] at hj
      exact (List.mem_singleton.mp hj).symm ▸ edge))
  intro i j left right
  by_contra match_
  obtain ⟨W,mem,using_⟩ := List.any_eq_true.mp (Bool.eq_true_of_ne_false match_)
  apply absent (witness G anchor chord rim anchorColour W (valid W mem) ?_)
  intro k hk
  rcases of_decide_eq_true using_ with eq|eq
  · rw [eq] at hk
    rcases List.mem_cons.mp hk with rfl|last
    · exact left
    exact (List.mem_singleton.mp last).symm ▸ right
  rw [eq] at hk
  rcases List.mem_cons.mp hk with rfl|last
  · exact right
  exact (List.mem_singleton.mp last).symm ▸ left

#print axioms rules_out
end Erdos556External.TeamC10BaseCertificate


/-! Christian Hissibini, private. Each used incompatibility below
is backed by its displayed circular order on ten vertices. -/
namespace Erdos556External.TeamC10BaseData

open TeamC10BaseCertificate C13ChordCover
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chord (i : Chord) : Edge := (#[(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (0, 8), (1, 9), (2, 10), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (0, 7), (1, 8), (2, 9), (3, 10), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10)] : Array Edge)[i.val]!

theorem chordInjective : Function.Injective chord := by decide +kernel

theorem chordComplete : ∀ e : Edge,e.1<e.2 → ¬onRim e → ¬jumpTwo e → ∃ i,chord i=e := by decide +kernel

def rows4 : List Witness := [
  ⟨[2],(fun i : Fin 10=>(#[0, 4, 3, 2, 5, 6, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[10],(fun i : Fin 10=>(#[0, 4, 5, 6, 7, 8, 9, 10, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[23],(fun i : Fin 10=>(#[0, 4, 3, 2, 1, 6, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[31],(fun i : Fin 10=>(#[0, 4, 5, 6, 7, 8, 9, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[4, 16],(fun i : Fin 10=>(#[0, 1, 2, 3, 4, 7, 6, 5, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[7, 19],(fun i : Fin 10=>(#[1, 8, 9, 10, 7, 6, 5, 4, 3, 2] : Array (Fin 11))[i.val]!)⟩,
  ⟨[8, 17],(fun i : Fin 10=>(#[0, 8, 9, 10, 6, 5, 4, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[5, 24],(fun i : Fin 10=>(#[0, 4, 3, 2, 7, 6, 5, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[28, 32],(fun i : Fin 10=>(#[0, 6, 7, 8, 9, 10, 4, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[0, 12],(fun i : Fin 10=>(#[0, 3, 2, 1, 5, 6, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[0, 20],(fun i : Fin 10=>(#[0, 3, 4, 5, 6, 7, 8, 9, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[12, 20],(fun i : Fin 10=>(#[0, 4, 3, 2, 9, 8, 7, 6, 5, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[1, 3],(fun i : Fin 10=>(#[0, 4, 1, 2, 3, 6, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[15, 27],(fun i : Fin 10=>(#[0, 1, 2, 3, 4, 8, 7, 6, 5, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[6, 18],(fun i : Fin 10=>(#[0, 7, 8, 9, 6, 5, 4, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[13, 25],(fun i : Fin 10=>(#[0, 1, 2, 6, 5, 4, 3, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[13, 29],(fun i : Fin 10=>(#[0, 4, 5, 6, 2, 1, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[25, 29],(fun i : Fin 10=>(#[0, 1, 7, 6, 5, 4, 3, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[9, 14],(fun i : Fin 10=>(#[0, 4, 5, 6, 7, 3, 2, 1, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[9, 30],(fun i : Fin 10=>(#[0, 4, 5, 6, 7, 8, 2, 1, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[14, 30],(fun i : Fin 10=>(#[0, 4, 5, 6, 7, 3, 2, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[22, 26],(fun i : Fin 10=>(#[0, 5, 6, 7, 8, 9, 4, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩]

def cover4 : Certificate Chord := .cover [[4, 16], [7, 19], [8, 17], [5, 24], [28, 32], [0, 12, 20], [1, 3], [15, 27], [6, 18], [13, 25, 29], [9, 14, 30], [22, 26], [21]]

theorem rows4Valid : rows4.all (routeValid (0,4) chord) := by decide +kernel

theorem cover4Valid : checked (conflict rows4)
    ((List.finRange 33).filter (fun i=>chord i≠(0,4) ∧ ¬banned rows4 i))
    13 cover4 := by decide +kernel

def rows5 : List Witness := [
  ⟨[13],(fun i : Fin 10=>(#[0, 5, 4, 3, 2, 6, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[21],(fun i : Fin 10=>(#[0, 5, 6, 7, 8, 9, 10, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[26],(fun i : Fin 10=>(#[0, 5, 6, 7, 8, 9, 4, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[29],(fun i : Fin 10=>(#[0, 5, 4, 3, 2, 1, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[0, 12],(fun i : Fin 10=>(#[0, 3, 2, 1, 5, 6, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[1, 20],(fun i : Fin 10=>(#[0, 5, 6, 7, 8, 9, 2, 3, 4, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[8, 17],(fun i : Fin 10=>(#[0, 8, 9, 10, 6, 5, 4, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[5, 14],(fun i : Fin 10=>(#[0, 1, 2, 3, 7, 6, 5, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[2, 11],(fun i : Fin 10=>(#[0, 4, 3, 2, 5, 6, 7, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[3, 15],(fun i : Fin 10=>(#[0, 1, 2, 3, 6, 5, 4, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[3, 27],(fun i : Fin 10=>(#[0, 5, 10, 9, 8, 7, 6, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[15, 27],(fun i : Fin 10=>(#[0, 1, 2, 3, 4, 8, 7, 6, 5, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[23, 30],(fun i : Fin 10=>(#[0, 1, 6, 5, 4, 3, 2, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[6, 18],(fun i : Fin 10=>(#[0, 7, 8, 9, 6, 5, 4, 3, 2, 1] : Array (Fin 11))[i.val]!)⟩,
  ⟨[4, 16],(fun i : Fin 10=>(#[0, 1, 2, 3, 4, 7, 6, 5, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[10, 19],(fun i : Fin 10=>(#[0, 1, 8, 7, 6, 5, 4, 3, 2, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[10, 28],(fun i : Fin 10=>(#[0, 5, 4, 3, 2, 10, 9, 8, 7, 6] : Array (Fin 11))[i.val]!)⟩,
  ⟨[19, 28],(fun i : Fin 10=>(#[0, 6, 5, 4, 3, 2, 1, 8, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[25, 32],(fun i : Fin 10=>(#[0, 1, 2, 3, 8, 7, 6, 5, 4, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[24, 31],(fun i : Fin 10=>(#[0, 1, 2, 7, 6, 5, 4, 3, 9, 10] : Array (Fin 11))[i.val]!)⟩,
  ⟨[7, 9],(fun i : Fin 10=>(#[0, 5, 4, 3, 2, 1, 9, 8, 7, 10] : Array (Fin 11))[i.val]!)⟩]

def cover5 : Certificate Chord := .cover [[0, 12], [1, 20], [8, 17], [5, 14], [2, 11], [3, 15, 27], [23, 30], [6, 18], [4, 16], [10, 19, 28], [25, 32], [24, 31], [7, 9]]

theorem rows5Valid : rows5.all (routeValid (0,5) chord) := by decide +kernel

theorem cover5Valid : checked (conflict rows5)
    ((List.finRange 33).filter (fun i=>chord i≠(0,5) ∧ ¬banned rows5 i))
    13 cover5 := by decide +kernel

end Erdos556External.TeamC10BaseData


/-! Christian Hissibini, private. Close the small even base of
Hamiltonian descent at C10 using the fixed eleven-cycle. -/
namespace Erdos556External.TeamC10Base

open RamseyC9 ExteriorBlockReduction C13ChordCover
open TeamC10BaseCertificate TeamC10BaseData
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "brandNineFactTen%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

macro "blocksFactTen%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BlockDecomposition name.getId))

private theorem noTwo (G : Graph 11) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 10) (a : Fin 11) : ¬G.Adj a (cycleStep a 2) := by
  let position (i : Fin 10) : Fin 11 := (#[0,2,3,4,5,6,7,8,9,10] : Array (Fin 11))[i.val]!
  have once : Function.Injective position := by decide +kernel
  have step : ∀ i, i=0 ∨ cycleStep (position i) 1=position (cycleStep i 1) := by decide +kernel
  intro extra
  apply avoid
  refine ⟨(fun i=>cycleStep a (position i).val),(cycleRotation_injective a).comp once,?_⟩
  intro i
  rcases step i with rfl|regular
  · change G.Adj (cycleStep a 0) (cycleStep a 2)
    have zero : cycleStep a 0=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rwa [zero]
  have eq : cycleStep (cycleStep a (position i).val) 1=cycleStep a (position (cycleStep i 1)).val := by
    rw [cycleStep_add]
    apply Fin.ext
    change (a.val+((position i).val+1))%11=(a.val+(position (cycleStep i 1)).val)%11
    rw [←show ((position i).val+1)%11=(position (cycleStep i 1)).val from congrArg Fin.val regular,Nat.add_mod_mod]
  change G.Adj (cycleStep a (position i).val) (cycleStep a (position (cycleStep i 1)).val)
  rw [←eq]
  exact rim _

private noncomputable def rimPairs : Finset Edge :=
  (Finset.univ : Finset Edge).filter (fun e=>e.1<e.2∧onRim e)

private theorem rimPairsCount : rimPairs.card=11 := by decide +kernel

private theorem count (G : Graph 11) (anchor : Edge) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (adjAnchor : G.Adj anchor.1 anchor.2) (avoid : ¬ContainsExact G 10)
    (rows : List Witness) (crit : Certificate Chord)
    (validRows : rows.all (routeValid anchor chord))
    (validCover : checked (conflict rows) ((List.finRange 33).filter
      (fun i=>chord i≠anchor ∧ ¬banned rows i)) 13 crit) : G.edgeCount≤25 := by
  classical
  let present : Finset Edge := (edgePairs 11).toFinset.filter (fun e=>G.Adj e.1 e.2)
  have countPresent : G.edgeCount=present.card := by
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter]
    have once := (blocksFactTen% RamseyC9.edgePairs_nodup) 11
    rw [←List.toFinset_card_of_nodup (once.filter _),List.toFinset_filter]
    simp only [present,decide_eq_true_eq]
  let used : Finset Chord := Finset.univ.filter (fun i=>chord i≠anchor ∧ G.Adj (chord i).1 (chord i).2)
  obtain ⟨noSingles,noPairs⟩ := rules_out G anchor chord rim adjAnchor avoid rows validRows
  have usedUpper : used.card≤13 := by
    apply sound (conflict rows) crit _ 13 used validCover
    · intro i chosen
      obtain ⟨different,edge⟩ := (Finset.mem_filter.mp chosen).2
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,?_⟩
      exact decide_eq_true ⟨different,fun bad=>noSingles i bad edge⟩
    intro i hi j hj
    exact noPairs i j (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp hj).2.2
  let rimAnchor := insert anchor rimPairs
  let f : Chord↪Edge := ⟨chord,chordInjective⟩
  have packed : present⊆rimAnchor∪used.map f := by
    intro e mem
    obtain ⟨presentPair,edge⟩ := Finset.mem_filter.mp mem
    have strict : e.1<e.2 := edgePairs_lt_of_mem (List.mem_toFinset.mp presentPair)
    by_cases isAnchor : e=anchor
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl isAnchor))
    by_cases perimeter : onRim e
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,strict,perimeter⟩)))
    have notTwo : ¬jumpTwo e := by
      intro claim
      obtain same|reverse := of_decide_eq_true claim
      · exact noTwo G rim avoid e.1 (same.symm ▸ edge)
      exact noTwo G rim avoid e.2 (reverse.symm ▸ G.symmetric edge)
    obtain ⟨i,found⟩ := chordComplete e strict perimeter notTwo
    exact Finset.mem_union_right _ (Finset.mem_map.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq=>isAnchor (found.symm.trans eq),found.symm ▸ edge⟩,found⟩)
  have cardPacked := Finset.card_le_card packed
  have union := Finset.card_union_le rimAnchor (used.map f)
  rw [Finset.card_map] at union
  have outer : rimAnchor.card≤12 :=
    (Finset.card_insert_le anchor rimPairs).trans (by rw [rimPairsCount])
  omega

private noncomputable def narrowPairs : Finset Edge :=
  (Finset.univ : Finset Edge).filter (fun e=>e.1<e.2 ∧ ¬jumpTwo e ∧
    cycleStep e.1 4≠e.2 ∧ cycleStep e.2 4≠e.1 ∧
    cycleStep e.1 5≠e.2 ∧ cycleStep e.2 5≠e.1)

private theorem narrowPairsCount : narrowPairs.card=22 := by decide +kernel

private theorem wide (G : Graph 11) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 10) (dense : 22<G.edgeCount) :
    ∃ a,G.Adj a (cycleStep a 4) ∨ G.Adj a (cycleStep a 5) := by
  classical
  by_contra! none
  let present : Finset Edge := (edgePairs 11).toFinset.filter (fun e=>G.Adj e.1 e.2)
  have countPresent : G.edgeCount=present.card := by
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter]
    have once := (blocksFactTen% RamseyC9.edgePairs_nodup) 11
    rw [←List.toFinset_card_of_nodup (once.filter _),List.toFinset_filter]
    simp only [present,decide_eq_true_eq]
  have subset : present⊆narrowPairs := by
    intro e mem
    obtain ⟨presentPair,edge⟩ := Finset.mem_filter.mp mem
    have strict : e.1<e.2 := edgePairs_lt_of_mem (List.mem_toFinset.mp presentPair)
    have notTwo : ¬jumpTwo e := by
      intro claim
      obtain same|reverse := of_decide_eq_true claim
      · exact noTwo G rim avoid e.1 (same.symm ▸ edge)
      exact noTwo G rim avoid e.2 (reverse.symm ▸ G.symmetric edge)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,strict,notTwo,
      fun h=>(none e.1).1 (h.symm ▸ edge), fun h=>(none e.2).1 (h.symm ▸ G.symmetric edge),
      fun h=>(none e.1).2 (h.symm ▸ edge), fun h=>(none e.2).2 (h.symm ▸ G.symmetric edge)⟩
  have h := Finset.card_le_card subset
  rw [narrowPairsCount,←countPresent] at h
  omega

theorem upper (G : Graph 11) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 10) : G.edgeCount≤25 := by
  by_cases small : G.edgeCount≤22
  · omega
  obtain ⟨a,link⟩ := wide G rim avoid (by omega)
  let f := fun i : Fin 11=>cycleStep a i.val
  have distinct : Function.Injective f := cycleRotation_injective a
  let K := G.induced f
  have equal : K.edgeCount=G.edgeCount :=
    (brandNineFactTen% RamseyC9.Graph.edgeCount_of_spanning_labels) G f distinct
  have steps : ∀ a i : Fin 11,cycleStep a (cycleStep i 1).val=cycleStep (cycleStep a i.val) 1 :=
    by decide +kernel
  have full (i : Fin 11) : K.Adj i (cycleStep i 1) := by
    change G.Adj (cycleStep a i.val) (cycleStep a (cycleStep i 1).val)
    rw [steps]
    exact rim _
  have no : ¬ContainsExact K 10 := by
    rintro ⟨w,once,links⟩
    exact avoid ⟨f∘w,distinct.comp once,links⟩
  have zero : f 0=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  rw [←equal]
  rcases link with first|second
  · have anchor : K.Adj 0 4 := by
      change G.Adj (f 0) (cycleStep a 4)
      rwa [zero]
    exact count K (0,4) full anchor no rows4 cover4 rows4Valid cover4Valid
  have anchor : K.Adj 0 5 := by
    change G.Adj (f 0) (cycleStep a 5)
    rwa [zero]
  exact count K (0,5) full anchor no rows5 cover5 rows5Valid cover5Valid

#print axioms upper

theorem base : TeamC10Hamiltonian.Base11 := by
  intro G _ dense hamiltonian
  let H := C12ShortCircumference.relation G
  obtain ⟨f,once,edges⟩ := (C12RimSplice.exact_iff G).mpr hamiltonian
  let K := H.induced f
  have full (i : Fin 11) : K.Adj i (cycleStep i 1) := edges i
  have equal : K.edgeCount=G.edgeCount := by
    rw [(brandNineFactTen% RamseyC9.Graph.edgeCount_of_spanning_labels) H f once,
      C12ShortCircumference.edge_count G]
  by_contra absent
  have avoid : ¬ContainsExact K 10 := by
    rintro ⟨w,wOnce,links⟩
    exact absent ((C12RimSplice.exact_iff G).mp ⟨f∘w,once.comp wOnce,links⟩)
  have cap := upper K full avoid
  omega

#print axioms base
end Erdos556External.TeamC10Base


/-! Exceptional starting bounds for the C10 exterior-block induction. -/
namespace Erdos556External.TeamC10Seeds

open RamseyC9 ExteriorBlockReduction TeamC10SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤19)
    (dense : NearQuarter 0 G) (edgeMinimum : 9*(n-1)<2*G.edgeCount) :
    ContainsExact G 10 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 11 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=10
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC10Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC10Hamiltonian.hamiltonian TeamC10Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order18 (G : Graph 18) (absent : ¬ContainsExact G 10) : G.edgeCount≤76 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order19 (G : Graph 19) (absent : ¬ContainsExact G 10) : G.edgeCount≤82 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order18
#check order19
#print axioms order18
#print axioms order19

end Erdos556External.TeamC10Seeds
