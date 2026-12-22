module
public meta import Lean.PrivateName
import all C13SixRemainder225

/-! Christian Hissibini, private. A remainder with 224 edges
and the certified caps after three deletions is bipartite or contains C₁₃. -/
namespace Erdos556External.C13SixRemainder224

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0


open C13SixRemainder225 (Quiet)

macro "lowerErase%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixRemainder225
    `Erdos556External.C13SixRemainder225.rowErase))
macro "lowerDelete%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixRemainder225
    `Erdos556External.C13SixRemainder225.delete))
macro "lowerQuiet%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixRemainder225
    `Erdos556External.C13SixRemainder225.quiet_iff_zero))
macro "lowerRowSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixRemainder225
    `Erdos556External.C13SixRemainder225.row_split))

private theorem row_drop {n : Nat} (G : Graph n) (W : Finset (Fin n)) (x y : Fin n) :
    (row G (W.erase x) y).card≤(row G W y).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))

private theorem at_most_one {n : Nat} (G : Graph n) {W : Finset (Fin n)}
    (size : W.card=31) (amount : G.edgeCountIn W.toList=224)
    (cap29 : ∀ S⊆W,S.card=29→G.edgeCountIn S.toList≤197) :
    (W.filter (fun x=>(row G W x).card=13)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨xW,dx⟩ := Finset.mem_filter.mp hx
  obtain ⟨yW,dy⟩ := Finset.mem_filter.mp hy
  have inY : y∈W.erase x := Finset.mem_erase.mpr ⟨fun eq=>ne eq.symm,yW⟩
  have d₁ := (lowerDelete%) G W xW
  have d₂ := (lowerDelete%) G (W.erase x) inY
  have c₁ := Finset.card_erase_add_one xW
  have c₂ := Finset.card_erase_add_one inY
  have bound := cap29 ((W.erase x).erase y) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (by omega)
  have drop := row_drop G W x y
  omega

private theorem no_low_triple {n : Nat} (G : Graph n) {W : Finset (Fin n)}
    (size : W.card=31) (amount : G.edgeCountIn W.toList=224)
    (cap28 : ∀ S⊆W,S.card=28→G.edgeCountIn S.toList≤183)
    {x y z : Fin n} (hx : x∈W) (hy : y∈W) (hz : z∈W)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ex : G.adj x y=true) (ez : G.adj y z=true)
    (dx : (row G W x).card≤14) (dy : (row G W y).card≤14) (dz : (row G W z).card≤14) : False := by
  classical
  let S := W.erase x
  let T := S.erase y
  have inY : y∈S := Finset.mem_erase.mpr ⟨xy.symm,hy⟩
  have inZ : z∈T := Finset.mem_erase.mpr ⟨yz.symm,Finset.mem_erase.mpr ⟨xz.symm,hz⟩⟩
  have c₁ := Finset.card_erase_add_one hx
  have c₂ := Finset.card_erase_add_one inY
  have c₃ := Finset.card_erase_add_one inZ
  have bound := cap28 (T.erase z)
    ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    (by change S.card+1=W.card at c₁;change T.card+1=S.card at c₂;omega)
  have d₁ := (lowerDelete%) G W hx
  have d₂ := (lowerDelete%) G S inY
  have d₃ := (lowerDelete%) G T inZ
  have rowX : x∈row G W y := Finset.mem_filter.mpr ⟨hx,(G.symm _ _).trans ex⟩
  have rowY : y∈row G S z := Finset.mem_filter.mpr ⟨inY,(G.symm _ _).trans ez⟩
  have cXY := Finset.card_erase_add_one rowX
  have cYZ := Finset.card_erase_add_one rowY
  change _=G.edgeCountIn S.toList+(row G W x).card at d₁
  rw [(lowerErase%)] at d₂ d₃
  change G.edgeCountIn S.toList=G.edgeCountIn T.toList+((row G W y).erase x).card at d₂
  have zDrop : (row G S z).card≤(row G W z).card := row_drop G W x z
  omega

private theorem joins_high {n : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (countA : 6≤A.card) (countB : B.card≤16)
    (rowA : ∀ x∈A,13≤(row G B x).card)
    {x y u v : Fin n} (hx : x∈B) (hy : y∈B) (xy : x≠y)
    (hu : u∈row G A x) (hv : v∈row G A y) (uv : u≠v)
    (edge : G.adj x y=true) : G.ContainsCycle 13 := by
  classical
  let D := (B.erase x).erase y
  have dis : Disjoint A D := apart.mono_right ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have overlap (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈A) (_ : a≠b) :
      5≤(row G D a∩row G D b).card := by
    have first := rowA a ha
    have second := rowA b hb
    have cap := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      : row G D a∪row G D b⊆D)
    have dCap : D.card≤B.card := Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have erow (z : Fin n) : (row G B z).card≤(row G D z).card+2 := by
      unfold D
      rw [(lowerErase%), (lowerErase%)]
      have loss (T : Finset (Fin n)) (x : Fin n) : T.card≤(T.erase x).card+1 := by
        by_cases hx : x∈T
        · exact (Finset.card_erase_add_one hx).ge
        rw [Finset.erase_eq_of_notMem hx]
        omega
      have pay := loss (row G B z) x
      have pay' := loss ((row G B z).erase x) y
      omega
    have counts := Finset.card_union_add_card_inter (row G D a) (row G D b)
    have aDel := erow a
    have bDel := erow b
    omega
  obtain ⟨P⟩ := C13SixDenseCutPaths.even_path G A D dis (r:=5) (by decide) countA overlap
    (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 uv
  have xA : x∉A := fun h=>Finset.disjoint_left.mp apart h hx
  have yA : y∉A := fun h=>Finset.disjoint_left.mp apart h hy
  have xOut : x∉A∪D := by simp [xA,D]
  have yOut : y∉A∪D := by simp [yA,D]
  have left : Disjoint ({x}:Set (Fin n)) (↑(A∪D):Set (Fin n)) :=
    Set.disjoint_left.mpr (by simpa using xOut)
  have right : Disjoint (({x}:Set (Fin n))∪↑(A∪D)) ({y}:Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro z hz eq
    rw [Set.mem_singleton_iff] at eq
    subst z
    exact hz.elim (fun h=>xy (Set.mem_singleton_iff.mp h).symm) yOut
  let Q := connect (cutSolo% G x) P left (Finset.mem_filter.mp hu).2
  let R := connect Q (cutSolo% G y) right ((G.symm _ _).trans (Finset.mem_filter.mp hv).2)
  exact closes G R ((G.symm _ _).trans edge)

theorem forbidden {n : Nat} (G : Graph n) (W : Finset (Fin n)) (size : W.card=31)
    (avoid : ¬G.ContainsCycle 13) (amount : G.edgeCountIn W.toList=224)
    (cap30 : ∀ S⊆W,S.card=30→G.edgeCountIn S.toList≤211)
    (cap29 : ∀ S⊆W,S.card=29→G.edgeCountIn S.toList≤197)
    (cap28 : ∀ S⊆W,S.card=28→G.edgeCountIn S.toList≤183)
    (noBip : ∀ A B : Finset (Fin n),Disjoint A B→A∪B=W→Quiet G A→Quiet G B→False) : False := by
  classical
  have degree (x : Fin n) (hx : x∈W) : 13≤(row G W x).card := by
    have count := Finset.card_erase_add_one hx
    have budget := cap30 (W.erase x) (Finset.erase_subset _ _) (by omega)
    have split := (lowerDelete%) G W hx
    omega
  let A := W.filter (fun x=>(row G W x).card≤14)
  let B := W\A
  let T := W.filter (fun x=>(row G W x).card=13)
  have aW : A⊆W := Finset.filter_subset _ _
  have tA : T⊆A := fun x hx=>by
    obtain ⟨xW,at13⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨xW,by omega⟩
  have apart : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb=>(Finset.mem_sdiff.mp hb).2 ha)
  have cover : A∪B=W := Finset.union_sdiff_of_subset aW
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,size] at sizes
  have aDeg (x : Fin n) (hx : x∈A) : (row G W x).card≤14 := (Finset.mem_filter.mp hx).2
  have bDeg (x : Fin n) (hx : x∈B) : 15≤(row G W x).card := by
    obtain ⟨inW,noA⟩ := Finset.mem_sdiff.mp hx
    by_contra! lower
    exact noA (Finset.mem_filter.mpr ⟨inW,by omega⟩)
  have one := at_most_one G size amount cap29
  change T.card≤1 at one
  have aSum : (∑ x∈A,(row G W x).card)+T.card=14*A.card := by
    have balance (x : Fin n) (hx : x∈A) :
        (row G W x).card+(if x∈T then 1 else 0)=14 := by
      have dx := aDeg x hx
      have low := degree x (aW hx)
      by_cases xT : x∈T
      · have eq := (Finset.mem_filter.mp xT).2
        simp [xT,eq]
      have not13 : (row G W x).card≠13 := fun h=>xT (Finset.mem_filter.mpr ⟨aW hx,h⟩)
      rw [if_neg xT]
      omega
    have bill := Finset.sum_congr rfl balance
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.card_eq_sum_ones,
      Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at bill
    have selected : A.filter (fun x=>x∈T)=T := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h=>⟨tA h,h⟩⟩
    rwa [selected] at bill
  have diag := diagonal G W
  rw [directed_rows,←cover,Finset.sum_union apart,cover,amount] at diag
  have countB := Finset.sum_le_sum (s:=B) bDeg
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at countB
  have largeA : 16≤A.card := by omega
  have smallB : B.card≤15 := by omega
  have matching (y : Fin n) (hy : y∈A) : (row G A y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx z hz
    by_contra ne
    obtain ⟨xA,eyx⟩ := Finset.mem_filter.mp hx
    obtain ⟨zA,eyz⟩ := Finset.mem_filter.mp hz
    have xy : x≠y := by rintro rfl;simp [G.loopless] at eyx
    have yz : y≠z := by rintro rfl;simp [G.loopless] at eyz
    exact no_low_triple G size amount cap28 (aW xA) (aW hy) (aW zA) xy ne yz
      ((G.symm _ _).trans eyx) eyz (aDeg x xA) (aDeg y hy) (aDeg z zA)
  have cross12 (x : Fin n) (hx : x∈A) : 12≤(row G B x).card := by
    have sum := (lowerRowSplit%) G apart cover x
    have low := degree x (aW hx)
    have one := matching x hx
    omega
  have quietA : Quiet G A := by
    intro x hx y hy edge
    have ne : x≠y := by rintro rfl;simp [G.loopless] at edge
    have common (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈A) (_ : a≠b) :
        6≤(row G B a∩row G B b).card := by
      have union := Finset.card_union_add_card_inter (row G B a) (row G B b)
      have cap := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        : row G B a∪row G B b⊆B)
      have ac := cross12 a ha
      have bc := cross12 b hb
      omega
    obtain ⟨P⟩ := C13SixDenseCutPaths.even_path G A B apart (r:=6) (by decide)
      (by omega) common hx hy ne
    exact avoid (closes G P ((G.symm _ _).trans edge))
  have rowA (x : Fin n) (hx : x∈A) : (row G B x).card=(row G W x).card := by
    have empty : row G A x=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy=>
      quietA x hx y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
    have split := (lowerRowSplit%) G apart cover x
    rw [empty,Finset.card_empty,Nat.zero_add] at split
    exact split.symm
  have cross13 (x : Fin n) (hx : x∈A) : 13≤(row G B x).card := (rowA x hx).symm ▸ degree x (aW hx)
  have bill := (nearBipSplit%) G A B apart
  rw [cover,amount,((lowerQuiet%) G A).mp quietA,Nat.zero_add,
    directed_rows,Finset.sum_congr rfl rowA] at bill
  have small : G.edgeCountIn B.toList≤1 := by omega
  by_cases quietB : Quiet G B
  · exact noBip A B apart cover quietA quietB
  unfold Quiet at quietB
  push Not at quietB
  obtain ⟨x,hx,y,hy,edge⟩ := quietB
  have adj : G.adj x y=true := by simpa using edge
  have ne : x≠y := by rintro rfl;simp [G.loopless] at adj
  have crossHigh (z : Fin n) (hz : z∈B) : 14≤(row G A z).card := by
    have split := (lowerRowSplit%) G apart cover z
    have min := bDeg z hz
    have cut := (lowerDelete%) G B hz
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(row G A x).card by have := crossHigh x hx;omega)
  obtain ⟨v,hv,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({u}:Finset (Fin n)).card<(row G A y).card by simp;have := crossHigh y hy;omega)
  exact avoid (joins_high G apart (by omega) (by omega) cross13 hx hy ne hu hv (by simpa [ne_comm] using out) adj)

#print axioms forbidden
end Erdos556External.C13SixRemainder224
