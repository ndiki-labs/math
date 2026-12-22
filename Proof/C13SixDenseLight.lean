module
import all C13SixLightAttachmentBound

/-! Christian Hissibini, private. The strict density threshold
recruits the shores in the real induced light graph. -/
namespace Erdos556External.C13SixDenseLight

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13SixNearCutBudget C13SixGoodCut C13SixGoodCutContacts
open C13CliqueSixLongBudget C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def retainedLower (a b e : Nat) : Nat := a-(a*b-e)/((b-6)/2+1)

def estimate (h a b e : Nat) : Nat :=
  h*(a+b-(retainedLower a b e+retainedLower b a e))+max h (max a b)

private theorem arithmetic : ∀ n : Fin 28,21≤n.val→∀ a : Fin 28,∀ e : Fin 183,
    let b := n.val-a.val
    C13SixLightCircumference.cap n.val<e.val→e.val≤a.val*b→
    max 6 ((a.val-6)/2+2)≤retainedLower a.val b e.val ∧
    max 6 ((b-6)/2+2)≤retainedLower b a.val e.val ∧
    6≤b-2*((b-6)/2) ∧ 6≤a.val-2*((a.val-6)/2) := by decide +kernel

theorem paid {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (avoid : ¬G.ContainsCycle 13)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true) :
    let H := marked G f W
    let L := W\H
    let e := G.edgeCountIn L.toList
    21≤L.card→L.card≤27→C13SixLightCircumference.cap L.card<e →
      ∃ a b : Nat,a+b=L.card ∧ e≤a*b ∧ directed G H L≤estimate H.card a b e := by
  classical
  intro H L e lower upper dense
  let F := inducedExterior G L
  let tag := exteriorEmbedding L
  have count : F.edgeCount=e := (oldExteriorEdges%) G L
  have bip : (relation F).Bipartite := by
    by_contra odd
    have free : ¬F.ContainsCycle 13 := by
      rintro ⟨w,inj,edges⟩
      exact avoid ⟨tag∘w,tag.injective.comp inj,edges⟩
    have small : C13SixLightCircumference.NoSeven (relation F) := by
      rintro ⟨w,edges⟩
      exact noSeven ⟨w.trans tag,edges⟩
    have high := C13SixLightCircumference.nonBipartite F (by omega) (by omega) small odd free
    rw [count] at high
    omega
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G L bip
  have exact := (denseThirtyCross%) G apart cover qa qb
  have measure := Finset.card_union_of_disjoint apart
  rw [cover] at measure
  have bVal : B.card=L.card-A.card := by omega
  have edgeCap : e≤A.card*B.card := by
    change G.edgeCountIn L.toList≤A.card*B.card
    rw [exact,directed_rows]
    exact (Finset.sum_le_sum (s:=A) (fun x (_ : x∈A)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) B))).trans_eq (by simp)
  have aFit : A.card<28 := by omega
  have table : ∀ a b : Fin 28,a.val+b.val≤27→a.val*b.val≤182 := by decide +kernel
  have maxEdge := table ⟨A.card,aFit⟩ ⟨B.card,by omega⟩ (by change A.card+B.card≤27;omega)
  change A.card*B.card≤182 at maxEdge
  let t := (B.card-6)/2
  let s := (A.card-6)/2
  have leftDeficit : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←exact]
  have rightDeficit : totalDefect G B A=B.card*A.card-e := by
    unfold totalDefect
    rw [symmetric G B A,←exact]
  have leftGood : retainedLower A.card B.card e≤(kept G A B t).card := by
    simpa only [retainedLower,leftDeficit,t] using C13SixGoodCut.size G A B t
  have rightGood : retainedLower B.card A.card e≤(kept G B A s).card := by
    simpa only [retainedLower,rightDeficit,s] using C13SixGoodCut.size G B A s
  obtain ⟨leftRoom,rightRoom,leftNear,rightNear⟩ := arithmetic ⟨L.card,by omega⟩ lower
    ⟨A.card,aFit⟩ ⟨e,by omega⟩ dense (by simpa only [←bVal] using edgeCap)
  change max 6 (s+2)≤retainedLower A.card (L.card-A.card) e at leftRoom
  change max 6 ((L.card-A.card-6)/2+2)≤retainedLower (L.card-A.card) A.card e at rightRoom
  change 6≤(L.card-A.card)-2*((L.card-A.card-6)/2) at leftNear
  change 6≤A.card-2*s at rightNear
  rw [←bVal] at leftRoom rightRoom leftNear
  let C : Cut G L := ⟨A,B,apart,cover,t,s,leftRoom.trans leftGood,rightRoom.trans rightGood,leftNear,rightNear⟩
  have sub : L⊆W\marked G f W := Finset.Subset.refl _
  have paid := C13SixLightAttachmentBound.cut_bound C M long out avoid sub
  change directed G H L≤H.card*(L.card-(good C).card)+max H.card (max A.card B.card) at paid
  have gSize : retainedLower A.card B.card e+retainedLower B.card A.card e≤(good C).card := by
    have sep : Disjoint (kept G A B t) (kept G B A s) :=
      apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    unfold good
    change _≤(kept G A B t∪kept G B A s).card
    rw [Finset.card_union_of_disjoint sep]
    exact Nat.add_le_add leftGood rightGood
  refine ⟨A.card,B.card,measure.symm,edgeCap,?_⟩
  unfold estimate
  rw [←measure]
  exact paid.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left gSize _)) _)

#print axioms paid
end Erdos556External.C13SixDenseLight

