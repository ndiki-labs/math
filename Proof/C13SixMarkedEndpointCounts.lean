module
public meta import Lean.PrivateName
import all C13SixCoreRichBudget

/-! Christian Hissibini, private. Count the physical marked endpoints
of short returns before charging their missing attachments. -/
namespace Erdos556External.C13SixMarkedEndpointCounts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13SixChordRowLimits C13SixReturnCredit
open C13SixMarkedReturnDebits (markLoss lengthLoss)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "markedPathTwo%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixMarkedReturnDebits
    `Erdos556External.C13SixMarkedReturnDebits.pathTwo))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

def unit (t : Fin 6) : Nat := if t=5 then 2 else 3

def fourCredit (h q : Nat) (t : Fin 6) : Nat :=
  markLoss t h+q*(unit t-contactCap t.val 4)

def fourEdgeCap (h q : Nat) : Nat :=
  (3*(h-q))/2+q*(h-q)+(RamseyC9.edgePairs q).length

private theorem credit_from (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6) (shape : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (k : Fin 5) (E : Finset (Fin n)) (sub : E⊆marked G f W)
    (paths : ∀ x∈E,∃ y∈marked G f W,Nonempty (On (relation G) k.val x y (↑W : Set (Fin n)))) :
    markLoss t (marked G f W).card+E.card*(unit t-contactCap t.val k.val)≤credit M (marked G f W) := by
  classical
  let H := marked G f W
  let b := contactCap t.val k.val
  let base := if t=5 then 1 else 0
  have mark (x : Fin n) (hx : x∈H) : (slots M x).card≤2 ∨ t≠5 := by
    by_cases top : t=5
    · left
      let P : On (relation G) 0 x x (↑W : Set (Fin n)) :=
        ⟨RamseyC9.Graph.SimplePath.single (relation G) x,fun _=>(Finset.mem_filter.mp hx).1⟩
      have payment := rowBound M long brief out off t shape 0 hx P
      simpa [top,show contactCap 5 0=2 by decide +kernel] using payment
    exact Or.inr top
  have charge (x : Fin n) (hx : x∈H) : base+(if x∈E then unit t-b else 0)≤3-(slots M x).card := by
    have ordinary := mark x hx
    by_cases xE : x∈E
    · obtain ⟨y,yH,⟨P⟩⟩ := paths x xE
      have certain := rowBound M long brief out off t shape k yH P
      change (slots M x).card≤b at certain
      by_cases top : t=5
      · simp only [xE,ite_true,base,unit,top] at *
        omega
      simp only [xE,ite_true,base,unit,top,ite_false,Nat.zero_add]
      omega
    by_cases top : t=5
    · simp only [xE,ite_false,base,top,ite_true,Nat.add_zero]
      omega
    simp [xE,base,top]
  have cost := Finset.sum_le_sum (s:=H) charge
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,Nat.nsmul_eq_mul] at cost
  change H.card*base+E.card*(unit t-b)≤credit M H at cost
  by_cases top : t=5 <;> simpa [H,b,base,markLoss,top] using cost

theorem four (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6) (shape : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c) :
    let H := marked G f W
    ∃ q≤H.card,G.edgeCountIn H.toList≤fourEdgeCap H.card q ∧ fourCredit H.card q t≤credit M H := by
  classical
  intro H
  let E := H.filter (fun x=>∃ y∈H,Nonempty (On (relation G) 4 x y (↑W : Set (Fin n))))
  let R := H\E
  have eH : E⊆H := Finset.filter_subset _ _
  have hW : H⊆W := Finset.filter_subset _ _
  have no : C13SixFourWalkBound.Free G R := by
    rintro x y ⟨P⟩
    have xR := head_mem P
    have yR := tail_mem P
    exact (Finset.mem_sdiff.mp xR).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp xR).1,y,
      (Finset.mem_sdiff.mp yR).1,⟨⟨P.path,fun i=>hW (Finset.mem_sdiff.mp (P.contained i)).1⟩⟩⟩)
  have dis : Disjoint E R := Finset.disjoint_left.mpr (fun _ e r=>(Finset.mem_sdiff.mp r).2 e)
  have cover : E∪R=H := Finset.union_sdiff_of_subset eH
  have fit := Finset.card_le_card eH
  have size : R.card=H.card-E.card := Finset.card_sdiff_of_subset eH
  have split := (liveEdgeSplit%) G E R dis
  rw [cover] at split
  have small := C13SixFourWalkBound.paid G R no
  have whole := C13CliqueNineShortBudget.edges_cap G E
  have edge : directed G E R≤E.card*R.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=E) (fun x (_ : x∈E)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) R))).trans_eq (by simp)
  refine ⟨E.card,fit,?_,credit_from M long brief W out off t shape 4 E eH (fun _ hx=>(Finset.mem_filter.mp hx).2)⟩
  unfold fourEdgeCap
  rw [←size]
  omega

theorem two (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6) (shape : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c) :
    let H := marked G f W
    let L := W\H
    markLoss t H.card≤credit M H ∧
      (G.edgeCountIn H.toList≤H.card/2 ∧ directed G H L≤L.card ∨
        markLoss t H.card+lengthLoss t 2≤credit M H) := by
  classical
  intro H L
  have hW : H⊆W := Finset.filter_subset _ _
  have base := credit_from M long brief W out off t shape 2 ∅ (Finset.empty_subset _) (by simp)
  refine ⟨by simpa using base,?_⟩
  by_cases existsPath : ∃ x∈H,∃ y∈H,Nonempty (On (relation G) 2 x y (↑W : Set (Fin n)))
  · obtain ⟨x,hx,y,hy,⟨P⟩⟩ := existsPath
    have ne : x≠y := by
      intro eq
      have key := P.path.injective (P.path.first.trans (eq.trans P.path.last.symm))
      change (0 : Fin 3)=2 at key
      exact (by decide : (0 : Fin 3)≠2) key
    let E : Finset (Fin n) := {x,y}
    have sub : E⊆H := Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
    have paths (z : Fin n) (hz : z∈E) : ∃ w∈H,Nonempty (On (relation G) 2 z w (↑W : Set (Fin n))) := by
      rcases (show z=x ∨ z=y from by simpa [E] using hz) with rfl|rfl
      · exact ⟨y,hy,⟨P⟩⟩
      exact ⟨x,hx,⟨⟨P.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using P.contained i.rev⟩⟩⟩
    have bill := credit_from M long brief W out off t shape 2 E sub paths
    have eCount : E.card=2 := Finset.card_pair ne
    rw [eCount] at bill
    right
    by_cases top : t=5 <;> simpa [unit,lengthLoss,top] using bill
  push Not at existsPath
  have thin (z : Fin n) (hz : z∈W) : (row G H z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
    let _ := existsPath x xH y yH
    exact isEmptyElim ((markedPathTwo%) W (hW xH) hz (hW yH) ne ((G.symm _ _).trans zx) zy)
  have inner := Finset.sum_le_sum (s:=H) (fun x hx=>thin x (hW hx))
  rw [←directed_rows,diagonal,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at inner
  have boundary := Finset.sum_le_sum (s:=L) (fun x hx=>thin x (Finset.mem_sdiff.mp hx).1)
  rw [←directed_rows,←symmetric G H L,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at boundary
  exact Or.inl ⟨by omega,boundary⟩

#print axioms four
#print axioms two
end Erdos556External.C13SixMarkedEndpointCounts

