module
import all C13CliqueTenLongPartition

/-! Christian Hissibini, private. Disjoint charges for the marked
vertices and for the edges from the terminal remainder into the route
and the clique. -/
namespace Erdos556External.C13CliqueTenLongPayments

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenLongGeometry
open C13CliqueTenLongPartition C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}

private theorem label_filter (M : Shortest G f 2) :
    retained M=((Finset.univ : Finset (Fin (M.length+1))).filter
      (fun i=>pathLabel M i∉marked G f)).map (pathLabel M) := by
  classical
  ext x
  simp only [retained,onPath,Finset.mem_sdiff,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,h,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨⟨i,rfl⟩,h⟩

theorem path_rows (M : Shortest G f 2) (i : Fin (M.length+1)) :
    (row G (retained M) (M.route.path.vertex i)).card≤2 := by
  classical
  rw [label_filter M,by_image]
  exact C13CliqueTenLongRows.bounded_on_path M _ i

private theorem away_rows (M : Shortest G f 2) (z : Fin n)
    (outside : z∈other M) : (row G (retained M) z).card≤3 := by
  classical
  obtain ⟨inR,notUnion⟩ := Finset.mem_sdiff.mp outside
  have clean : z∉Set.range M.route.path.vertex :=
    fun h=>notUnion (Finset.mem_union_left _ ((in_path M z).mpr h))
  rw [label_filter M,by_image]
  exact C13CliqueTenLongRows.bounded_off_path M _ z ((outside_clique z).mp inR) clean

theorem edges_on_path (M : Shortest G f 2) :
    G.edgeCountIn (retained M).toList≤(retained M).card := by
  classical
  have each (z : Fin n) (here : z∈retained M) : (row G (retained M) z).card≤2 := by
    obtain ⟨i,rfl⟩ := (in_path M z).mp (Finset.mem_sdiff.mp here).1
    exact path_rows M i
  have h := Finset.sum_le_sum each
  rw [←directed_rows,C13PartitionEdgeLedger.diagonal,Finset.sum_const,Nat.nsmul_eq_mul] at h
  omega

theorem multiple_charge (M : Shortest G f 2) (long : 11≤M.length)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn (marked G f).toList+directed G (retained M) (marked G f)+
      directed G (other M) (marked G f)≤(exteriorSet f).card-(middleSet M).card := by
  classical
  let S := middleSet M
  let R := exteriorSet f
  let X := marked G f
  let P := retained M
  let W := other M
  have left (a : Fin n) (ar : a∈R) : (row G X a).card≤(if a∈S then 0 else 1) := by
    by_cases safe : a∈S
    · rw [ite_eq_left safe]
      suffices empty : row G X a=∅ by rw [empty];simp
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨i,lo,hi,rfl⟩ := (in_protected M a).mp safe
      have cert := (in_marked b).mp (Finset.mem_filter.mp hb).1
      exact C13CliqueTenLongRows.safe_neighborhood M long i lo hi cert.1 cert.2 (Finset.mem_filter.mp hb).2
    rw [ite_eq_right safe]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨mx,ax⟩ := Finset.mem_filter.mp hx
    obtain ⟨my,ay⟩ := Finset.mem_filter.mp hy
    have p := (in_marked x).mp mx
    have q := (in_marked y).mp my
    exact disjoint_neighbors G f clique avoid p.1 ((outside_clique a).mp ar) q.1 p.2 q.2
      ((G.symm _ _).trans ax) ay
  have total := Finset.sum_le_sum (s:=R) left
  rw [←directed_rows] at total
  have fee : (∑ a∈R,if a∈S then (0:Nat) else 1)=(R\S).card := by
    rw [show (∑ a∈R,if a∈S then (0:Nat) else 1)=∑ a∈R,if a∉S then 1 else 0 by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a∈S <;> simp [h]]
    rw [←Finset.sum_filter,←Finset.sdiff_eq_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  rw [fee,Finset.card_sdiff_of_subset (protected_exterior M)] at total
  obtain ⟨_,_,_,xp,xw,pw,_,tiles⟩ := partition M
  have split : directed G R X=directed G X X+directed G P X+directed G W X := by
    calc
      directed G R X=directed G ((X∪P)∪W) X := congrArg (fun D=>directed G D X) tiles.symm
      _ = _ := by rw [cut_union_left G _ _ _ (Finset.disjoint_union_left.mpr ⟨xw,pw⟩),
        cut_union_left G _ _ _ xp]
  rw [split,C13PartitionEdgeLedger.diagonal] at total
  change 2*G.edgeCountIn X.toList+directed G P X+directed G W X≤R.card-S.card at total
  change G.edgeCountIn X.toList+directed G P X+directed G W X≤R.card-S.card
  omega

theorem shared_charge (M : Shortest G f 2) (long : 11≤M.length)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (noEleven : ForbidsEleven G)
    (j : Nat) (ends : j=2→Multiple G f M.route.x ∧ Multiple G f M.route.y) :
    let K := cliqueSet f
    let R := exteriorSet f
    let X := marked G f
    let S := middleSet M
    let P := retained M
    let W := other M
    directed G R K+directed G W P+(if j=2 then W.card else 0)≤
      R.card-S.card+8*X.card+3*W.card := by
  classical
  intro K R X S P W
  let lost := if j=2 then 1 else 0
  have cliqueRow (z : Fin n) : (row G K z).card=(attachments G f z).card :=
    by_image G Finset.univ f z
  have perVertex (z : Fin n) (hz : z∈R) :
      (row G K z).card+(if z∈W then (row G P z).card+lost else 0)≤
      (if z∈S then 0 else 1)+(if z∈X then 8 else 0)+(if z∈W then 3 else 0) := by
    rw [cliqueRow]
    by_cases outside : z∈W
    · obtain ⟨_,outsideUnion⟩ := Finset.mem_sdiff.mp outside
      have offPath : z∉Set.range M.route.path.vertex :=
        fun h=>outsideUnion (Finset.mem_union_left _ ((in_path M z).mpr h))
      have noX : z∉X := fun h=>outsideUnion (Finset.mem_union_right _ h)
      have noS : z∉S := fun h=>by
        obtain ⟨i,_,_,eq⟩ := (in_protected M z).mp h
        exact offPath ⟨i,eq⟩
      have cap : (attachments G f z).card≤1 :=
        by by_contra! marked; exact noX ((in_marked z).mpr ⟨(outside_clique z).mp hz,marked⟩)
      have pCap := away_rows M z outside
      change (row G P z).card≤3 at pCap
      simp only [ite_eq_left outside,ite_eq_right noS,ite_eq_right noX,Nat.add_zero]
      by_cases certain : j=2
      · have both := ends certain
        by_cases touches : 0<(attachments G f z).card
        · have empty : row G P z=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro y hy
            obtain ⟨present,adj⟩ := Finset.mem_filter.mp hy
            obtain ⟨onRoute,notMark⟩ := Finset.mem_sdiff.mp present
            obtain ⟨i,rfl⟩ := (in_path M y).mp onRoute
            have interior : 0 < i.val ∧ i.val<M.length := by
              by_contra! bad
              have bound := i.isLt
              have endpoint : i.val=0 ∨ i.val=M.length := by omega
              have markedAt : Multiple G f (M.route.path.vertex i) := by
                rcases endpoint with first|last
                · have atZero : M.route.path.vertex (0 : Fin (M.length+1))=M.route.x := M.route.path.first
                  rw [show i=(0 : Fin (M.length+1)) from Fin.ext first,atZero]
                  exact both.1
                rw [show i=Fin.last M.length from Fin.ext last,M.route.path.last]
                exact both.2
              exact notMark ((in_marked _).mpr ⟨M.route.exterior i,markedAt⟩)
            exact C13CliqueTenLongRows.no_attachment_to_interior M long both.1 both.2 i
              interior.1 interior.2 ((outside_clique z).mp hz) offPath touches adj
          rw [empty,Finset.card_empty]
          simp only [lost,ite_eq_left certain]
          omega
        simp only [lost,ite_eq_left certain]
        omega
      simp only [lost,ite_eq_right certain]
      omega
    by_cases safe : z∈S
    · obtain ⟨i,lo,hi,rfl⟩ := (in_protected M z).mp safe
      have empty := no_attachment M i lo (by omega) ⟨by omega,by omega⟩
      simp [empty,outside]
    by_cases multiple : z∈X
    · have cap := cap_attachments G f clique noEleven ((outside_clique z).mp hz)
      simpa only [ite_eq_right outside,ite_eq_right safe,ite_eq_left multiple,Nat.add_zero] using cap
    have cap : (attachments G f z).card≤1 :=
      by by_contra! many;exact multiple ((in_marked z).mpr ⟨(outside_clique z).mp hz,many⟩)
    simpa only [ite_eq_right outside,ite_eq_right safe,ite_eq_right multiple,Nat.add_zero] using cap
  have Wsub : W⊆R := Finset.sdiff_subset
  have Xsub : X⊆R := Finset.filter_subset _ _
  have h := Finset.sum_le_sum (s:=R) perVertex
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←directed_rows] at h
  have goals : (∑ z∈R,if z∈W then (row G P z).card+lost else 0)=directed G W P+lost*W.card := by
    rw [←Finset.sum_filter,show R.filter (fun z=>z∈W)=W by ext z; simp only [Finset.mem_filter];exact ⟨And.right,fun hz=>⟨Wsub hz,hz⟩⟩,
      Finset.sum_add_distrib,←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm W.card lost]
  have marks : (∑ z∈R,if z∈X then (8:Nat) else 0)=8*X.card := by
    rw [←Finset.sum_filter,show R.filter (fun z=>z∈X)=X by ext z; simp only [Finset.mem_filter];exact ⟨And.right,fun hz=>⟨Xsub hz,hz⟩⟩,
      Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have outer : (∑ z∈R,if z∈W then (3:Nat) else 0)=3*W.card := by
    rw [←Finset.sum_filter,show R.filter (fun z=>z∈W)=W by ext z; simp only [Finset.mem_filter];exact ⟨And.right,fun hz=>⟨Wsub hz,hz⟩⟩,
      Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have simple : (∑ z∈R,if z∈S then (0:Nat) else 1)=R.card-S.card := by
    rw [show (∑ z∈R,if z∈S then (0:Nat) else 1)=∑ z∈R,if z∉S then 1 else 0 by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈S <;> simp [hx]]
    rw [←Finset.sum_filter,←Finset.sdiff_eq_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
      Finset.card_sdiff_of_subset (protected_exterior M)]
  rw [goals,simple,marks,outer] at h
  have factor : lost*W.card=(if j=2 then W.card else 0) := by
    unfold lost
    split <;> simp
  rw [factor] at h
  omega

#print axioms edges_on_path
#print axioms multiple_charge
#print axioms shared_charge
end Erdos556External.C13CliqueTenLongPayments
