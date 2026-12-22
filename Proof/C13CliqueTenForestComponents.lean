module
import all C13CliqueTenForestMarks
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini, private. Each exterior tree is charged by its
order, with a correction for an isolated vertex or the unique heavy
two-vertex component. -/
namespace Erdos556External.C13CliqueTenForestComponents

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenLongGeometry
open C13CliqueTenForest C13CliqueTenForestMarks C13CliqueTenRowLedger SimpleGraph
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}

noncomputable def degree (G : Graph n) (f : Fin 10 ↪ Fin n) (x : Vertex f) : Nat := by
  classical
  exact (graph G f).degree x

theorem degree_component (forest : (graph G f).IsAcyclic) (C : Component G f) :
    (∑ x∈vertices C,degree G f x)+2=2*(vertices C).card := by
  classical
  let H := graph G f
  let : Fintype ↥C.supp := Fintype.ofFinite _
  let T := C.toSimpleGraph
  let inc : ↥C.supp ↪ Vertex f := ⟨Subtype.val,Subtype.val_injective⟩
  have filter (x : ↥C.supp) :
      (T.neighborFinset x).map inc=H.neighborFinset x.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,mem,rfl⟩ := Finset.mem_map.mp hz
      exact (SimpleGraph.mem_neighborFinset H _ _).mpr
        ((C.toSimpleGraph_adj x.property w.property).mp ((SimpleGraph.mem_neighborFinset T _ _).mp mem))
    intro hz
    have edge := (SimpleGraph.mem_neighborFinset H _ _).mp hz
    have contains : z∈C.supp := C.mem_supp_of_adj_mem_supp x.property edge
    exact Finset.mem_map.mpr ⟨⟨z,contains⟩,
      (SimpleGraph.mem_neighborFinset T _ _).mpr ((C.toSimpleGraph_adj x.property contains).mpr edge),rfl⟩
  have same (x : ↥C.supp) : T.degree x=degree G f x.val := by
    have count := congrArg Finset.card (filter x)
    rw [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at count
    exact count
  have total := SimpleGraph.sum_degrees_eq_twice_card_edges T
  simp_rw [same] at total
  have total' : (∑ x : ↥C.supp,degree G f x.val)=2*T.edgeFinset.card := total
  rw [←Finset.sum_subtype (vertices C) (in_support C) (degree G f)] at total'
  have tree := forest.isTree_connectedComponent C
  have cap := tree.card_edgeFinset
  have count : Fintype.card ↥C.supp=(vertices C).card := by
    rw [←Fintype.card_coe (vertices C)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x=>(in_support C x).symm))
  change T.edgeFinset.card+1=Fintype.card ↥C.supp at cap
  rw [count] at cap
  omega

theorem component_charge (forest : (graph G f).IsAcyclic) (C : Component G f)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (noEleven : ForbidsEleven G)
    (avoid : ¬G.ContainsCycle 13) (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) :
    (∑ x∈vertices C,(degree G f x+2*contacts G f x))≤
      14*(vertices C).card+4*(if (vertices C).card=1 then 1 else 0)+
      10*(if exceptional C then 1 else 0) := by
  classical
  let U := vertices C
  let s := U.card
  let mark := U.filter (fun x=>2≤contacts G f x)
  let charge := ∑ x∈U,contacts G f x
  have deg := degree_component forest C
  change (∑ x∈U,degree G f x)+2=2*s at deg
  have cap (x : Vertex f) : contacts G f x≤9 := cap_attachments G f clique noEleven x.property
  have markMem (x : Vertex f) : x∈mark ↔ x∈U ∧ 2≤contacts G f x := Finset.mem_filter
  change (∑ x∈U,(degree G f x+2*contacts G f x))≤
    14*s+4*(if s=1 then 1 else 0)+10*(if exceptional C then 1 else 0)
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  change (∑ x∈U,degree G f x)+2*charge≤_
  by_cases alone : s=1
  · have h := Finset.sum_le_sum (s:=U) (fun x _=>cap x)
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at h
    change charge≤s*9 at h
    rw [ite_eq_left alone]
    omega
  have sPositive : 0<s := by
    obtain ⟨x,mem⟩ := C.nonempty_supp
    exact Finset.card_pos.mpr ⟨x,(in_support C x).mpr mem⟩
  by_cases few : mark.card≤1
  · have row (x : Vertex f) (hx : x∈U) : contacts G f x≤1+(if x∈mark then 8 else 0) := by
      by_cases seen : x∈mark
      · simpa [seen] using cap x
      have bound : ¬2≤contacts G f x := fun m=>seen ((markMem x).mpr ⟨hx,m⟩)
      simpa [seen] using (show contacts G f x≤1 by omega)
    have h := Finset.sum_le_sum (s:=U) row
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,←Finset.sum_filter,
      show U.filter (fun x=>x∈mark)=mark by
        ext x
        simp only [Finset.mem_filter,markMem]
        tauto,
      Finset.sum_const,Nat.nsmul_eq_mul] at h
    change charge≤s+mark.card*8 at h
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge few)
  have xData := (markMem x).mp hx
  have yData := (markMem y).mp hy
  have quiet (z : Vertex f) (hz : z∈U) (zx : z≠x) (zy : z≠y) : contacts G f z=0 := by
    by_contra! live
    exact no_third xData.1 yData.1 hz ne zx.symm zy.symm xData.2 yData.2
      (Nat.pos_of_ne_zero live) clique avoid noLong
  have eighteen : charge≤18 := by
    have pay (v : Vertex f) (hv : v∈U) :
        contacts G f v≤(if v=x then 9 else 0)+(if v=y then 9 else 0) := by
      by_cases vx : v=x
      · rw [ite_eq_left vx]
        exact (cap v).trans (Nat.le_add_right _ _)
      by_cases vy : v=y
      · rw [ite_eq_right vx,ite_eq_left vy,Nat.zero_add]
        exact cap v
      rw [quiet v hv vx vy]
      exact Nat.zero_le _
    have h := Finset.sum_le_sum (s:=U) pay
    have atX : U.filter (fun v=>v=x)={x} := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨And.right,fun h=>⟨h.symm ▸ xData.1,h⟩⟩
    have atY : U.filter (fun v=>v=y)={y} := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨And.right,fun h=>⟨h.symm ▸ yData.1,h⟩⟩
    rw [Finset.sum_add_distrib,←Finset.sum_filter,atX,←Finset.sum_filter,atY,
      Finset.sum_singleton,Finset.sum_singleton] at h
    exact h
  by_cases enough : 3≤s
  · omega
  have two : s=2 := by omega
  by_cases heavy : exceptional C
  · rw [ite_eq_left heavy]
    omega
  have sparse : ∃ v∈U,contacts G f v≤3 := by
    by_contra! all
    exact heavy ⟨two,all⟩
  obtain ⟨z,hz,little⟩ := sparse
  have q := Finset.sum_erase_add U (contacts G f) hz
  have rest := Finset.sum_le_sum (s:=U.erase z) (fun x _=>cap x)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hz] at rest
  change (∑ x∈U.erase z,contacts G f x)≤(s-1)*9 at rest
  change (∑ x∈U.erase z,contacts G f x)+contacts G f z=charge at q
  rw [ite_eq_right heavy]
  omega

#print axioms degree_component
#print axioms component_charge
end Erdos556External.C13CliqueTenForestComponents
