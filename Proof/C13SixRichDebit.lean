module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13SixRichRim

/-! Christian Hissibini, private. More than twice as many marked edges
as marked vertices requires a dense six-vertex set. All six of its
vertices lose their contacts to the shortest return. -/
namespace Erdos556External.C13SixRichDebit

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "markedSixFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixMarkedEdges name.getId))
macro "splitSixRich%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem two_without_rich (H : Finset (Fin n)) (free : C13CliqueSixMarkedEdges.Free G H)
    (small : ∀ A⊆H,A.card=6→G.edgeCountIn A.toList≤12) :
    G.edgeCountIn H.toList≤2*H.card := by
  classical
  let claim (S : Finset (Fin n)) := S⊆H → G.edgeCountIn S.toList≤2*S.card
  suffices claim H from this (Finset.Subset.refl H)
  refine Finset.strongInductionOn (p:=claim) H ?_
  intro S ih included
  by_cases empty : S=∅
  · simp [empty,Graph.edgeCountIn]
  by_cases low : ∃ z∈S,(row G S z).card≤2
  · obtain ⟨z,hz,dz⟩ := low
    let R := S.erase z
    have sub : R⊆S := Finset.erase_subset _ _
    have close : ({z} : Finset (Fin n))∪R=S := by rw [Finset.singleton_union];exact Finset.insert_erase hz
    have apart : Disjoint ({z} : Finset (Fin n)) R := Finset.disjoint_left.mpr (by
      intro x hx hR
      obtain rfl := Finset.mem_singleton.mp hx
      exact (Finset.notMem_erase _ _) hR)
    have count := (splitSixRich%) G {z} R apart
    rw [close,directed_rows,Finset.sum_singleton] at count
    have one : G.edgeCountIn ({z} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    have rowBound : (row G R z).card≤(row G S z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ sub)
    have rest := ih R (Finset.erase_ssubset hz) (sub.trans included)
    have size : R.card+1=S.card := Finset.card_erase_add_one hz
    omega
  push Not at low
  obtain ⟨A,aSub,positive,fit,closed⟩ := (markedSixFact% Erdos556External.C13CliqueSixMarkedEdges.rim_component)
    G S (Finset.nonempty_iff_ne_empty.mpr empty)
    ((markedSixFact% Erdos556External.C13CliqueSixMarkedEdges.staysFree) free included) low
  let R := S\A
  have apart : Disjoint A R := Finset.disjoint_left.mpr (fun _ h h'=> (Finset.mem_sdiff.mp h').2 h)
  have cover : A∪R=S := Finset.union_sdiff_of_subset aSub
  have parts := Finset.card_union_of_disjoint apart
  rw [cover] at parts
  have remSub : R⊆S := Finset.sdiff_subset
  have remLess : R⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨remSub,fun eq=>by rw [eq] at parts;omega⟩
  have rest := ih R remLess (remSub.trans included)
  have capA : G.edgeCountIn A.toList≤2*A.card := by
    by_cases full : A.card=6
    · have eCap := small A (aSub.trans included) full
      omega
    have checked : ∀ k : Fin 6,(RamseyC9.edgePairs k.val).length≤2*k.val := by decide +kernel
    exact (C13CliqueNineShortBudget.edges_cap G A).trans (checked ⟨A.card,by omega⟩)
  have cut : directed G A R=0 := by
    unfold directed
    exact Finset.sum_eq_zero (fun x hx=>Finset.sum_eq_zero (fun y hy=>ite_eq_right (closed x hx y hy)))
  have edges := (splitSixRich%) G A R apart
  rw [cover] at edges
  omega

private theorem missing {W : Finset (Fin n)} (M : Shortest G f 6) (long : 11≤M.length)
    (fresh : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x : Fin n} (hx : x∈marked G f W)
    (endsHere : ∃ y∈marked G f W,Nonempty (On (relation G) 5 x y (↑W : Set (Fin n)))) :
    slots M x=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hit
  obtain ⟨i,eq,edge⟩ := (witnessed M x j).mp hit
  obtain ⟨xW,xMarked⟩ := Finset.mem_filter.mp hx
  let P := M.route.path
  have fromStart : 0<(attachments G f M.route.x).card := Finset.card_pos.mpr
    ⟨M.route.a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,M.route.first⟩⟩
  have fromEnd : 0<(attachments G f M.route.y).card := Finset.card_pos.mpr
    ⟨M.route.b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,M.route.last⟩⟩
  obtain ⟨y,hy,⟨Q⟩⟩ := endsHere
  have yMarked := (Finset.mem_filter.mp hy).2
  have dis : Disjoint (Set.range P.vertex) (↑W : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun z hz hzW=>off z hzW hz)
  have test {k : Nat} {a : Fin n} {c : Fin 6}
      (low : k≤1) (initial : On (relation G) k a (P.vertex i) (Set.range P.vertex))
      (first : G.adj a (f c)=true) : False := by
    obtain ⟨b,mem,other⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({c} : Finset (Fin 6)).card<(attachments G f y).card by simp;omega)
    have ne : b≠c := by simpa using other
    let whole := connect initial Q dis ((G.symm _ _).trans edge)
    have clean (i : Fin (k+1+5+1)) : whole.path.vertex i∉Set.range f := by
      rcases whole.contained i with ⟨v,hv⟩|whereV
      · exact hv ▸ M.route.exterior v
      exact fresh _ whereV
    have impossible := M.minimal (k+1+5) (by omega) ⟨a,y,c,b,ne.symm,first,attached mem,whole.path,clean⟩
    omega
  by_cases left : i.val≤1
  · let cut := segment P 0 i (Nat.zero_le _)
    let on : On (relation G) i.val M.route.x (P.vertex i) (Set.range P.vertex) :=
      ⟨cut.path.reframe P.first rfl,fun u=>by obtain ⟨k,_,_,w⟩ := cut.contained u;exact ⟨k,w⟩⟩
    exact test left on M.route.first
  by_cases right : M.length-i.val≤1
  · let cut := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
    let on : On (relation G) (M.length-i.val) M.route.y (P.vertex i) (Set.range P.vertex) :=
      ⟨cut.path.reverse.reframe P.last rfl,fun u=>by obtain ⟨k,_,_,w⟩ := cut.contained u.rev;exact ⟨k,w⟩⟩
    exact test right on M.route.last
  by_cases mid : 5 ≤ i.val
  · obtain ⟨b,a,ne,xLink,leftLink⟩ := distinct_labels xMarked fromStart
    exact C13CliqueSixLongGeometry.no_early_attachment M i mid (by omega) x (fresh _ xW) (off _ xW)
      ((G.symm _ _).trans edge) a b leftLink xLink ne.symm
  obtain ⟨a,b,ne,xLink,rightLink⟩ := distinct_labels xMarked fromEnd
  exact C13CliqueSixLongGeometry.no_late_attachment M i (by omega) (by omega) x (fresh _ xW) (off _ xW)
    edge a b xLink rightLink ne

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    let H := marked G f W
    let j := C13CliqueSixPathContacts.ends M
    let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
    G.edgeCountIn H.toList≤5*H.card/2 ∧
      (G.edgeCountIn H.toList≤2*H.card ∨
        (6≤H.card ∧ fee+18≤4*W.card+C13CliqueSixOffContacts.bonus W.card j)) := by
  intro H j fee
  let cost (x : Fin n) := (slots M x).card+(if 0<(attachments G f x).card then 1 else 0)
  have sub : H⊆W := Finset.filter_subset _ _
  have markFree : C13CliqueSixMarkedEdges.Free G H := by
    intro x y
    rintro ⟨P⟩
    exact no_six M long out (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>sub (P.contained i)⟩⟩
  have payH := C13CliqueSixMarkedEdges.paid G H markFree
  refine ⟨by omega,?_⟩
  by_cases light : G.edgeCountIn H.toList≤2*H.card
  · exact Or.inl light
  push Not at light
  have some : ∃ A⊆H,A.card=6 ∧ 13≤G.edgeCountIn A.toList := by
    by_contra! no
    have e := two_without_rich H markFree (fun A incl size=>by have := no A incl size;omega)
    omega
  obtain ⟨A,aSub,aSize,aDense⟩ := some
  let V := W\A
  have aW := aSub.trans sub
  have vW : V⊆W := Finset.sdiff_subset
  have apart : Disjoint A V := Finset.disjoint_left.mpr (fun _ h h'=> (Finset.mem_sdiff.mp h').2 h)
  have cover : A∪V=W := Finset.union_sdiff_of_subset aW
  have tally := Finset.card_union_of_disjoint apart
  rw [cover,aSize] at tally
  have zero (x : Fin n) (hx : x∈A) : cost x≤1 := by
    obtain ⟨y,hy,⟨Q⟩⟩ := C13SixRichRim.start G A aSize aDense hx
    have res := missing M long out off (aSub hx) ⟨y,aSub hy,⟨⟨Q.path,fun i=>aW (Q.contained i)⟩⟩⟩
    unfold cost
    rw [res,Finset.card_empty]
    split <;> omega
  have bill := Finset.sum_le_sum (s:=A) zero
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,aSize] at bill
  have pay := C13CliqueSixOffContacts.paid M long V (fun x hx=>out x (vW hx)) (fun x hx=>off x (vW hx))
  change (∑ x∈V,cost x)≤4*V.card+C13CliqueSixOffContacts.bonus V.card j at pay
  have rest : C13CliqueSixOffContacts.bonus V.card j≤C13CliqueSixOffContacts.bonus W.card j := by
    unfold C13CliqueSixOffContacts.bonus
    exact min_le_min (by omega) le_rfl
  have total : (∑ x∈W,cost x)=(∑ x∈A,cost x)+(∑ x∈V,cost x) := by
    rw [←Finset.sum_union apart,cover]
  have six := Finset.card_le_card aSub
  right
  change 6≤H.card ∧ (∑ x∈W,cost x)+18≤4*W.card+C13CliqueSixOffContacts.bonus W.card j
  omega

#print axioms paid
end Erdos556External.C13SixRichDebit
