module
public meta import Lean.PrivateName
import all C13SixActiveChain

/-! Christian Hissibini, private. Saturation of the exterior
contact budget recruits an eleven-edge path with live endpoints. -/
namespace Erdos556External.C13SixLiveRims

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SixActiveChain C13SixNearCutBudget C12RostaFrame
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep cycleStep_add cycleStep_period)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "liveCircumference%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSevenCircumference
    `Erdos556External.C13CliqueSevenCircumference.combine))

macro "liveEdgeSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

private theorem at_ten {n : Nat} (G : RamseyC9.Graph n) (avoid : ¬G.HasCycleAtLeast 10) :
    2*G.edgeCount≤9*(n-1) := by
  have small : ∀ q : Fin 10,2*(RamseyC9.edgePairs q.val).length≤9*(q.val-1) := by decide +kernel
  apply (liveCircumference%) G 10 9 avoid (by decide) small
  intro s H body connected short
  have cap := KopylovEven.kopylov_even (m:=5) H (by decide) body connected short
  have six : Nat.choose 6 2=15 := by decide
  have eight : Nat.choose 8 2=28 := by decide
  norm_num [six,eight] at cap
  omega

private theorem at_twelve {n : Nat} (G : RamseyC9.Graph n) (avoid : ¬G.HasCycleAtLeast 12) :
    2*G.edgeCount≤11*(n-1) := by
  have small : ∀ q : Fin 12,2*(RamseyC9.edgePairs q.val).length≤11*(q.val-1) := by decide +kernel
  apply (liveCircumference%) G 12 11 avoid (by decide) small
  intro s H body connected short
  have cap := KopylovEven.kopylov_even (m:=6) H (by decide) body connected short
  have seven : Nat.choose 7 2=21 := by decide
  have ten : Nat.choose 10 2=45 := by decide
  norm_num [seven,ten] at cap
  omega

private noncomputable def lift {n k : Nat} {G : Graph n} (A : Finset (Fin n))
    (w : Fin k→Fin A.card) (inj : Function.Injective w)
    (edge : ∀ i : Fin k,
      (relation (inducedExterior G A)).Adj (w i) (w (cycleStep i 1))) : Rim G k := by
  refine ⟨⟨exteriorEmbedding A ∘ w,(exteriorEmbedding A).injective.comp inj⟩,?_⟩
  intro i j eq
  have same : cycleStep i 1=j := Fin.ext eq.symm
  rw [←same]
  exact edge i

theorem excludes {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n)) (width : W.card=31)
    (out : ∀ z∈W,z∉Set.range f) (avoid : ¬G.ContainsCycle 13)
    (aLow : 28≤(live G (f:=f) W).card)
    (dense : 209≤G.edgeCountIn W.toList) : False := by
  classical
  let A := live G (f:=f) W
  let Z := W\A
  have aW : A⊆W := Finset.filter_subset _ _
  change 28≤A.card at aLow
  have aHi : A.card≤31 := (Finset.card_le_card aW).trans_eq width
  have zSize : Z.card=31-A.card := by rw [←width];exact Finset.card_sdiff_of_subset aW
  have zSmall : Z.card≤3 := by omega
  have apart : Disjoint A Z := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : A∪Z=W := Finset.union_sdiff_of_subset aW
  have sum := (liveEdgeSplit%) G A Z apart
  rw [cover] at sum
  have little := C13CliqueNineShortBudget.edges_cap G Z
  have limit : ∀ s : Fin 4,(RamseyC9.edgePairs s.val).length≤3 := by decide +kernel
  have zEdge : G.edgeCountIn Z.toList≤3 := little.trans (limit ⟨Z.card,by omega⟩)
  have cross : directed G A Z≤A.card*Z.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=A) (fun x (_ : x∈A)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) Z))).trans_eq (by simp)
  let F := inducedExterior G A
  have noLong : ¬(relation F).HasCycleAtLeast 12 := by
    rintro ⟨k,large,w,inj,edges⟩
    let R : Rim G k := lift A w inj edges
    let start : Fin k := ⟨0,by omega⟩
    let stop := cycleStep start 11
    obtain ⟨P⟩ := (C13PathsOnDisjointSets.rim G R (l:=11) (by omega)
      (Or.inl rfl : cycleStep start 11=stop ∨ cycleStep stop 11=start))
    have inA (i : Fin k) : R.vertices i∈A := (oldExteriorMem%) A (w i)
    have path : On (relation G) 11 (R.vertices start) (R.vertices stop) (↑W : Set (Fin n)) :=
      ⟨P.path,fun i=>by obtain ⟨j,eq⟩ := P.contained i;exact eq ▸ aW (inA j)⟩
    exact C13SixActiveChain.forbidden M long W out avoid zSmall (inA start) (inA stop) ⟨path⟩
  have bill := at_twelve (relation F) noLong
  rw [C12ShortCircumference.edge_count,(oldExteriorEdges%) G A] at bill
  change 2*G.edgeCountIn A.toList≤11*(A.card-1) at bill
  have table : ∀ a : Fin 32,28≤a.val→
      (11*(a.val-1))/2+3+(31-a.val)*(a.val-10)<209 ∧
      (9*(a.val-1))/2+3+a.val*(31-a.val)<209 := by decide +kernel
  have limits := table ⟨A.card,by omega⟩ aLow
  change 11*(A.card-1)/2+3+(31-A.card)*(A.card-10)<209 ∧
    9*(A.card-1)/2+3+A.card*(31-A.card)<209 at limits
  rw [←zSize] at limits
  have heavy : ∃ z∈Z,A.card-9≤(row G A z).card := by
    by_contra! no
    have each (z : Fin n) (hz : z∈Z) : (row G A z).card≤A.card-10 := by have := no z hz;omega
    have paid := Finset.sum_le_sum (s:=Z) each
    rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,←symmetric G A Z] at paid
    have compare := limits.1
    omega
  obtain ⟨z,zZ,wide⟩ := heavy
  have has : (relation F).HasCycleAtLeast 10 := by
    by_contra no
    have small := at_ten (relation F) no
    rw [C12ShortCircumference.edge_count,(oldExteriorEdges%) G A] at small
    change 2*G.edgeCountIn A.toList≤9*(A.card-1) at small
    have compare := limits.2
    omega
  obtain ⟨k,lower,w,inj,edges⟩ := has
  have kUpper : k≤11 := by
    by_contra! wrong
    exact noLong ⟨k,by omega,w,inj,edges⟩
  let R : Rim G k := lift A w inj edges
  let S := Finset.univ.map R.vertices
  have sSize : S.card=k := by simp [S]
  have mem (i : Fin k) : R.vertices i∈A := (oldExteriorMem%) A (w i)
  have sA : S⊆A := by intro x hx;obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx;exact mem i
  have together := Finset.card_union_add_card_inter S (row G A z)
  have roomUnion := Finset.card_le_card (Finset.union_subset sA (Finset.filter_subset _ _)
    : S∪row G A z⊆A)
  obtain ⟨u,inBoth⟩ := Finset.card_pos.mp (show 0<(S∩row G A z).card by omega)
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp inBoth).1
  have zi : G.adj z (R.vertices i)=true := (Finset.mem_filter.mp (Finset.mem_inter.mp inBoth).2).2
  obtain ⟨v,hv,offRim⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card<(row G A z).card by omega)
  have vA : v∈A := (Finset.mem_filter.mp hv).1
  let start := cycleStep i (k-9)
  have turn : cycleStep start 9=i := by
    change cycleStep (cycleStep i (k-9)) 9=i
    rw [cycleStep_add,Nat.sub_add_cancel (by omega : 9≤k)]
    exact cycleStep_period i
  obtain ⟨P⟩ := (C13PathsOnDisjointSets.rim G R (l:=9) (by omega)
    (Or.inl turn : cycleStep start 9=i ∨ cycleStep i 9=start))
  have zA : z∉A := (Finset.mem_sdiff.mp zZ).2
  have dis : Disjoint (Set.range R.vertices) ({z}: Set (Fin n)) := Set.disjoint_left.mpr (by
    intro y yh eq
    obtain ⟨j,rfl⟩ := yh
    exact zA ((Set.mem_singleton_iff.mp eq) ▸ mem j))
  have disV : Disjoint (Set.range R.vertices ∪ ({z}: Set (Fin n))) ({v}:Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro y hy eq
    rw [Set.mem_singleton_iff] at eq
    subst y
    rcases hy with on|eq
    · obtain ⟨j,rfl⟩ := on
      exact offRim (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    exact zA ((Set.mem_singleton_iff.mp eq) ▸ vA)
  let Q := connect P (cutSolo% G z) dis ((G.symm _ _).trans zi)
  let chain := connect Q (cutSolo% G v) disV (Finset.mem_filter.mp hv).2
  have inW (i : Fin 12) : chain.path.vertex i∈W := by
    rcases chain.contained i with (on|atZ)|atV
    · obtain ⟨j,eq⟩ := on
      exact eq ▸ aW (mem j)
    · rw [Set.mem_singleton_iff] at atZ
      rw [atZ]
      exact (Finset.mem_sdiff.mp zZ).1
    rw [Set.mem_singleton_iff] at atV
    rw [atV]
    exact aW vA
  exact C13SixActiveChain.forbidden M long W out avoid zSmall (mem start) vA ⟨⟨chain.path,inW⟩⟩

#print axioms excludes
end Erdos556External.C13SixLiveRims

