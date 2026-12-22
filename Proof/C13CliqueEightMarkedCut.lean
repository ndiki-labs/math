module
import all C13CliqueEightLongGeometry
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. In the off-path remainder, any
two light vertices each having at least three marked neighbors have
disjoint marked neighborhoods. -/
namespace Erdos556External.C13CliqueEightMarkedCut

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem cap {n : Nat} (G : Graph n) (f : Fin 8 ↪ Fin n) (L H : Finset (Fin n))
    (apart : Disjoint L H) (lightOutside : ∀ z∈L,z∉Set.range f) (heavyOutside : ∀ z∈H,z∉Set.range f)
    (mark : ∀ z∈H,2≤(attachments G f z).card)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13) :
    directed G L H≤2*L.card+H.card := by
  classical
  let D := L.filter (fun x=>3≤(row G H x).card)
  have noOverlap (x : Fin n) (xD : x∈D) (y : Fin n) (yD : y∈D) (different : x≠y) :
      Disjoint (row G H x) (row G H y) := by
    apply Finset.disjoint_left.mpr
    intro z zx zy
    obtain ⟨xL,mx⟩ := Finset.mem_filter.mp xD
    obtain ⟨yL,my⟩ := Finset.mem_filter.mp yD
    obtain ⟨zH,xz⟩ := Finset.mem_filter.mp zx
    obtain ⟨_,yz⟩ := Finset.mem_filter.mp zy
    obtain ⟨a,ax,az⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({z} : Finset (Fin n)).card < (row G H x).card by simp;omega)
    obtain ⟨d,dy,avoidPair⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({z,a} : Finset (Fin n)).card < (row G H y).card by
        have := Finset.card_insert_le z ({a} : Finset (Fin n))
        simp only [Finset.card_singleton] at this
        omega)
    obtain ⟨aH,xa⟩ := Finset.mem_filter.mp ax
    obtain ⟨dH,yd⟩ := Finset.mem_filter.mp dy
    have cross {i j : Fin n} (il : i∈L) (jh : j∈H) : i≠j :=
      fun eq=>Finset.disjoint_left.mp apart il (eq.symm ▸ jh)
    have az' : a≠z := by simpa using az
    have dz : d≠z := fun eq=>avoidPair (by simp [eq])
    have da : d≠a := fun eq=>avoidPair (by simp [eq])
    have ax' := (cross xL aH).symm
    have ay := (cross yL aH).symm
    have zx' := (cross xL zH).symm
    have zy' := (cross yL zH).symm
    have dx := (cross xL dH).symm
    have dy' := (cross yL dH).symm
    let word : Fin 5→Fin n := ![a,x,z,y,d]
    have once : Function.Injective word := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [word] at eq ⊢ <;> omega
    have axEdge : G.adj a x=true := (G.symm _ _).trans xa
    have zyEdge : G.adj z y=true := (G.symm _ _).trans yz
    let path : (relation G).SimplePath 4 a d := ⟨word,once,rfl,rfl,by
      intro i
      change G.adj (word i.castSucc) (word i.succ)=true
      fin_cases i <;> assumption⟩
    have clean (i : Fin 5) : path.vertex i∉Set.range f := by
      change word i∉Set.range f
      fin_cases i
      · exact heavyOutside a aH
      · exact lightOutside x xL
      · exact heavyOutside z zH
      · exact lightOutside y yL
      · exact heavyOutside d dH
    obtain ⟨u,v,ne,au,dv⟩ := distinct_labels (mark a aH) (show 0<(attachments G f d).card by
      have := mark d dH
      omega)
    exact avoid (forbidden_length G f clique (by decide) (by decide) ⟨a,d,u,v,ne,au,dv,path,clean⟩)
  have unionSub : D.biUnion (row G H)⊆H := by
    intro z mem
    obtain ⟨x,_,hit⟩ := Finset.mem_biUnion.mp mem
    exact Finset.mem_of_mem_filter z hit
  have hot := Finset.card_le_card unionSub
  rw [Finset.card_biUnion (fun x hx y hy ne=>noOverlap x hx y hy ne)] at hot
  have point (x : Fin n) (hx : x∈L) :
      (row G H x).card ≤ 2+(if x∈D then (row G H x).card else 0) := by
    split
    · omega
    have h : ¬3≤(row G H x).card := fun le=>‹x∉D› (Finset.mem_filter.mpr ⟨hx,le⟩)
    omega
  have sum := Finset.sum_le_sum (s:=L) point
  have exactD : L.filter (fun x=>x∈D)=D := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun h=>⟨Finset.mem_of_mem_filter x h,h⟩⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,←Finset.sum_filter,exactD] at sum
  rw [directed_rows]
  omega

#print axioms cap
end Erdos556External.C13CliqueEightMarkedCut
