module
public meta import Lean.PrivateName
import all C5ExteriorDegreeLedger
import all C5ZeroEdgeAttachments
import all C5ExteriorSideCounts

/-! Large rows use only the isolated shore vertices. Each such
vertex reserves one edge to the centre, leaving at most D−1 edges
for the large rows under a whole-graph degree cap D. -/
namespace Erdos556External.C5LargeAttachmentCapacity

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5NeighbourhoodEdges C5ExteriorSideCounts
open scoped BigOperators
set_option autoImplicit false

private theorem row_inside {n : Nat} (G : Graph n) (v x : Fin n)
    (avoid : ¬ G.ContainsCycle 5) (hx : x ∈ largeRows G v) :
    row G v x ⊆ isolates G v := by
  obtain ⟨outer, large⟩ := Finset.mem_filter.mp hx
  obtain ⟨apart, far⟩ := Finset.mem_sdiff.mp outer
  have vx : v ≠ x := (Finset.mem_erase.mp apart).1.symm
  have noVX : ¬ (relation G).Adj v x := fun edge =>
    far (Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge⟩)
  intro u hu
  have vu := (Finset.mem_filter.mp hu).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, vu⟩, fun b hb =>
    Bool.eq_false_of_not_eq_true
      (isolate_neighbours G v avoid noVX vx large hu b (Finset.mem_filter.mp hb).2)⟩

private theorem degree_as_sum {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    G.degreeIn S.toList x=∑ y∈S,if G.adj x y then 1 else 0 := by
  rw [degree_card,←Finset.sum_filter]
  simp

theorem cut_comm {n : Nat} (G : Graph n) (S T : Finset (Fin n)) :
    G.cutCount S.toList T.toList=G.cutCount T.toList S.toList := by
  classical
  rw [cut_sum,cut_sum]
  simp only [degree_as_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases e : G.adj x y=true
  · have reverse : G.adj y x=true := (relation G).symmetric e
    simp [e,reverse]
  have reverse : G.adj y x≠true := fun e' => e ((relation G).symmetric e')
  simp [e,reverse]

theorem cap {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    (D : Nat) (wholeDeg : ∀ x, G.degree x≤D) :
    (∑ x∈largeRows G v,(row G v x).card) + (isolates G v).card ≤
      (isolates G v).card * D := by
  classical
  let I := isolates G v
  let T := largeRows G v
  let V : Finset (Fin n) := {v}
  let W := T∪V
  let H := relation G
  have iNear (x : Fin n) (hx : x∈I) : H.Adj v x :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have noV : v∉T := by
    intro hv
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1 rfl
  have split : Disjoint T V := Finset.disjoint_left.mpr (by
    intro x hx hV
    have eq : x=v := Finset.mem_singleton.mp hV
    exact noV (eq ▸ hx))
  have apart : Disjoint I W := by
    apply Finset.disjoint_left.mpr
    intro x hx hW
    rcases Finset.mem_union.mp hW with xT|xV
    · have p := large_subset G v xT
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp p).1).2
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1)
    have xv : x=v := Finset.mem_singleton.mp xV
    exact H.loopless v (xv ▸ iNear x hx)
  have star (x : Fin n) (hx : x∈I) : G.degreeIn V.toList x = 1 := by
    rw [degree_card]
    have join : V.filter (fun y=>G.adj x y=true)=V := by
      ext y
      have edge : G.adj x v=true := (relation G).symmetric (iNear x hx)
      by_cases same : y=v
      · subst y
        simp [V,edge]
      simp [V,same]
    rw [join]
    simp [V]
  have rowOf (x : Fin n) (hx : x∈T) : I.filter (fun y=>G.adj x y=true)=row G v x := by
    have within := row_inside G v x avoid hx
    ext y
    constructor
    · intro member
      obtain ⟨yI,xy⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,iNear y yI,xy⟩
    intro member
    exact Finset.mem_filter.mpr ⟨within member,(Finset.mem_filter.mp member).2.2⟩
  have sumRows : G.cutCount T.toList I.toList = ∑ x∈T,(row G v x).card := by
    rw [cut_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [degree_card,rowOf x hx]
  have splitBill : G.cutCount I.toList W.toList =
      (∑ x∈T,(row G v x).card)+I.card := by
    rw [cut_sum]
    have oneTerm (x : Fin n) (hx : x∈I) :
        G.degreeIn W.toList x=G.degreeIn T.toList x+1 := by
      simp only [degree_card,W,Finset.filter_union]
      rw [Finset.card_union_of_disjoint (split.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [←degree_card G V x,star x hx]
    rw [Finset.sum_congr rfl oneTerm,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
      ←cut_sum,cut_comm G I T,sumRows]
  have paid := C5ExteriorIncidentBudget.incident_le G I W apart D (fun x _ => wholeDeg x)
  rw [splitBill] at paid
  change (∑ x∈T,(row G v x).card)+I.card≤I.card*D
  omega

theorem count_cap {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    (D : Nat) (wholeDeg : ∀ x, G.degree x≤D) :
    3*(largeRows G v).card+(isolates G v).card≤(isolates G v).card*D := by
  classical
  have exactBound := cap G v avoid D wholeDeg
  have bill := Finset.sum_le_sum (s:=largeRows G v)
    (fun x hx=>(Finset.mem_filter.mp hx).2 : ∀ x∈largeRows G v, 3≤(row G v x).card)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at bill
  omega

macro "capacityLedgerPrivate%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodBudget name.getId))

theorem cut_le {n : Nat} (G : Graph n) (v : Fin n) :
    let B := insert v (near G v)
    G.cutCount (exterior G v).toList B.toList ≤
      (singleRows G v).card+2*(twice G v).card+
        (∑ x∈largeRows G v,(row G v x).card) := by
  classical
  intro B
  let H := relation G
  let N := near G v
  let E := exterior G v
  let M := multiple G v
  let T := largeRows G v
  let Q := twice G v
  let R := lowerRows G v
  let Z := zeroRows G v
  let L := singleRows G v
  change G.cutCount E.toList B.toList ≤ L.card+2*Q.card+(∑ x∈T,(row G v x).card)
  have shape : E=(Finset.univ.erase v) \ N := by
    ext x
    simp [E,exterior,N,Finset.mem_sdiff,Finset.mem_erase,not_or]
  have tSpec (x : Fin n) : x∈T ↔ x∈E ∧ 3≤(row G v x).card := by
    unfold T largeRows
    rw [←shape]
    exact Finset.mem_filter
  have tIn : T⊆M := fun x hx=>Finset.mem_filter.mpr
    ⟨((tSpec x).mp hx).1,by have := ((tSpec x).mp hx).2; omega⟩
  obtain ⟨uQT,sQT,_⟩ := (capacityLedgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition) M T tIn
  change T∪Q=M at uQT
  change Disjoint T Q at sQT
  obtain ⟨uMR,sMR,_⟩ := (capacityLedgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition)
    E M (Finset.filter_subset _ _)
  change M∪R=E at uMR
  change Disjoint M R at sMR
  obtain ⟨uZL,sZL,_⟩ := (capacityLedgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition)
    R Z (Finset.filter_subset _ _)
  change Z∪L=R at uZL
  change Disjoint Z L at sZL
  have notNear (x : Fin n) (hx : x∈E) : v≠x ∧ ¬H.Adj v x := by
    have free := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun eq=>free (eq ▸ Finset.mem_insert_self _ _),
      fun link=>free (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, link⟩))⟩
  have attachment (x : Fin n) (hx : x∈E) : B.filter (fun y=>G.adj x y=true)=row G v x := by
    have noV : G.adj x v≠true := fun link=>(notNear x hx).2 (H.symmetric link)
    ext y
    by_cases atV : y=v
    · subst y
      simp [B,row,noV]
    simp [B,near,row,atV]
  have cutE : G.cutCount E.toList B.toList=∑ x∈E,(row G v x).card := by
    rw [(capacityLedgerPrivate% Erdos556External.C5NeighbourhoodBudget.across)]
    exact Finset.sum_congr rfl (fun x hx=>congrArg Finset.card (attachment x hx))
  have lBill : (∑ x∈L,(row G v x).card)≤L.card := by
    simpa using Finset.sum_le_sum (s:=L) (fun x hx=>(C5ExteriorSingles.single_size G v x hx).le)
  have zBill : (∑ x∈Z,(row G v x).card)=0 :=
    Finset.sum_eq_zero (fun _ hx=>(Finset.mem_filter.mp hx).2)
  have qBill : (∑ x∈Q,(row G v x).card)≤2*Q.card := by
    have term (x : Fin n) (hx : x∈Q) : (row G v x).card≤2 := by
      obtain ⟨inM,notT⟩ := Finset.mem_sdiff.mp hx
      by_contra! many
      exact notT ((tSpec x).mpr ⟨(Finset.mem_filter.mp inM).1,by omega⟩)
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Q) term
  rw [cutE,←uMR,Finset.sum_union sMR,←uQT,Finset.sum_union sQT,
    ←uZL,Finset.sum_union sZL,zBill,Nat.zero_add]
  omega

#print axioms cut_le
#print axioms cap
#print axioms count_cap
end Erdos556External.C5LargeAttachmentCapacity
