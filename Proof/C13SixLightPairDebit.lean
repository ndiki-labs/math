module
public meta import Lean.PrivateName
import all C13ColourSixLiveFrontier
import all C13SixDenseLight

/-! Christian Hissibini, private. Many common marked neighbours
of two light vertices constrain both the marked graph and its cut. -/
namespace Erdos556External.C13SixLightPairDebit

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueTenRowLedger C13CliqueSevenBipartiteCore
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "pairSix%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixCoreLight
    `Erdos556External.C13CliqueSixCoreLight.six))

variable {n : Nat} {G : Graph n} {H L : Finset (Fin n)}

def common (G : Graph n) (H : Finset (Fin n)) (u v : Fin n) : Finset (Fin n) :=
  row G H u∩row G H v

private theorem neighbour_degree (apart : Disjoint H L) (free : Free G H L) {u v : Fin n}
    (uL : u∈L) (vL : v∈L) (uv : u≠v) (many : 5≤(common G H u v).card)
    {x y : Fin n} (hx : x∈common G H u v) (hy : y∈row G H x) :
    (row G H y).card≤1 := by
  classical
  by_contra! large
  obtain ⟨z,hz,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset (Fin n)).card<(row G H y).card by simp;omega)
  obtain ⟨yH,xyEdge⟩ := Finset.mem_filter.mp hy
  obtain ⟨zH,yzEdge⟩ := Finset.mem_filter.mp hz
  have xH := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
  have xy : x≠y := by rintro rfl;simp [G.loopless] at xyEdge
  have yz : y≠z := by rintro rfl;simp [G.loopless] at yzEdge
  have zx : z≠x := by simpa using out
  have bound3 : ({x,y,z}:Finset (Fin n)).card≤3 := by simp [xy,yz,zx.symm]
  obtain ⟨a,ha,af⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,y,z}:Finset (Fin n)).card<(common G H u v).card by omega)
  have bound4 : ({a,x,y,z}:Finset (Fin n)).card≤4 := by
    have fit := Finset.card_insert_le a ({x,y,z}:Finset (Fin n))
    omega
  obtain ⟨b,hb,bf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,x,y,z}:Finset (Fin n)).card<(common G H u v).card by omega)
  obtain ⟨aH,ua⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp ha).1
  obtain ⟨bH,ub⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hb).1
  have vb := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
  have vx := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have diff {a b : Fin n} (aH : a∈H) (bL : b∈L) : a≠b :=
    fun h=>Finset.disjoint_left.mp apart aH (h.symm ▸ bL)
  have af' : a≠x ∧ a≠y ∧ a≠z := by simpa using af
  have bf' : b≠a ∧ b≠x ∧ b≠y ∧ b≠z := by simpa using bf
  have nodup : [a,u,b,v,x,y,z].Nodup := by
    simp [bf'.1.symm, af'.1, af'.2.1, af'.2.2, uv, bf'.2.1, bf'.2.2.1, bf'.2.2.2, xy, yz, zx.symm,
      diff aH uL, (diff bH uL).symm, diff aH vL, diff bH vL, (diff xH uL).symm, (diff xH vL).symm,
      (diff yH uL).symm, (diff yH vL).symm, (diff zH uL).symm, (diff zH vL).symm]
  have inside (q : Fin n) (mem : q∈[a,u,b,v,x,y,z]) : q∈H∪L := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Finset.mem_union_left _ aH
    · exact Finset.mem_union_right _ uL
    · exact Finset.mem_union_left _ bH
    · exact Finset.mem_union_right _ vL
    · exact Finset.mem_union_left _ xH
    · exact Finset.mem_union_left _ yH
    exact Finset.mem_union_left _ zH
  exact (pairSix%) free a u b v x y z aH zH nodup inside
    ((G.symm _ _).trans ua) ub ((G.symm _ _).trans vb) vx xyEdge yzEdge

theorem marked_paid (apart : Disjoint H L) (free : Free G H L) {u v : Fin n}
    (uL : u∈L) (vL : v∈L) (uv : u≠v) (many : 5≤(common G H u v).card) :
    let t := (common G H u v).card
    G.edgeCountIn H.toList≤t/2+(H.card-t)+5*(H.card-t)/2 := by
  classical
  intro t
  let C := common G H u v
  let R := H\C
  have cH : C⊆H := (Finset.inter_subset_left : C⊆row G H u).trans (Finset.filter_subset _ _)
  have rH : R⊆H := Finset.sdiff_subset
  have rSize : R.card=H.card-t := Finset.card_sdiff_of_subset cH
  have sep : Disjoint C R := Finset.disjoint_left.mpr (fun _ hc hr=>(Finset.mem_sdiff.mp hr).2 hc)
  have cover : C∪R=H := Finset.union_sdiff_of_subset cH
  have Csmall (q : Fin n) (qH : q∈H) : (row G C q).card≤1 := by
    by_cases empty : row G C q=∅
    · simp [empty]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨xC,edge⟩ := Finset.mem_filter.mp hx
    have rowH : q∈row G H x := Finset.mem_filter.mpr ⟨qH,(G.symm _ _).trans edge⟩
    have cap := neighbour_degree apart free uL vL uv many xC rowH
    exact (Finset.card_le_card (Finset.filter_subset_filter _ cH)).trans cap
  have cd := diagonal G C
  rw [directed_rows] at cd
  have inner := Finset.sum_le_sum (s:=C) (fun x hx=>Csmall x (cH hx))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,cd] at inner
  have cross := Finset.sum_le_sum (s:=R) (fun x hx=>Csmall x (rH hx))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,←directed_rows,←symmetric G C R] at cross
  have freeR : C13CliqueSixMarkedEdges.Free G R := by
    intro x y
    rintro ⟨P⟩
    exact free x (rH (head_mem P)) y (rH (tail_mem P))
      ⟨⟨P.path,fun i=>Finset.mem_union_left L (rH (P.contained i))⟩⟩
  have rest := C13CliqueSixMarkedEdges.paid G R freeR
  have tally := (liveEdgeSplit%) G C R sep
  rw [cover] at tally
  change 2*G.edgeCountIn C.toList≤t at inner
  omega

#print axioms marked_paid
end Erdos556External.C13SixLightPairDebit

