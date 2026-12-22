module
public meta import Lean.PrivateName
import all C13BrandtPrescribedBipartite
import all C13DefectPacking
import Mathlib.Tactic.Linarith

/-! Christian Hissibini, private. Balance a dense bipartite graph
while retaining the prescribed endpoints. The missing edges of
the balanced cut are taken from the original physical deficit. -/
namespace Erdos556External.C13BrandtBalancedRemainder

open RamseyC12
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects member)
open C13BrandtPrescribedBipartite (absent)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384

macro "brandtDeficit%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DefectPacking name.getId))

private theorem rooted_subset {n k : Nat} (S : Finset (Fin n)) (x : Fin n) (xIn : x∈S)
    (enough : k+1≤S.card) :
    ∃ A : Fin (k+1) ↪ Fin n,A 0=x ∧ (∀ i,A i∈S) := by
  classical
  have count : (S.erase x).card+1=S.card := Finset.card_erase_add_one xIn
  obtain ⟨tail,sub,size⟩ := Finset.exists_subset_card_eq (s:=S.erase x) (n:=k) (by omega)
  have exactly : Fintype.card (↥(tail : Set (Fin n)))=k := (Fintype.card_coe tail).trans size
  let e : Fin k ≃ ↥(tail : Set (Fin n)) :=
    (finCongr exactly.symm).trans (Fintype.equivFin _).symm
  let label : Fin (k+1)→Fin n := Fin.cases x (fun j=>(e j).val)
  have survive (j : Fin k) : (e j).val∈S.erase x := sub (e j).property
  have inject : Function.Injective label := by
    intro u v eq
    induction u using Fin.cases <;> induction v using Fin.cases
    · rfl
    · rename_i j
      have h : x=(e j).val := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h.symm).elim
    · rename_i j
      have h : (e j).val=x := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h).elim
    rename_i i j
    exact congrArg Fin.succ (e.injective (Subtype.ext eq))
  refine ⟨⟨label,inject⟩,rfl,?_⟩
  intro i
  induction i using Fin.cases with
  | zero => exact xIn
  | succ j => exact Finset.mem_of_mem_erase (survive j)

private theorem deficit {n a b e : Nat} (positive : 1≤n) (size : a+b=n) (fit : e≤a*b)
    (dense : (n-1)*(n-1)+4<4*e) : a*b-e+2≤b := by
  let d := a*b-e
  have exact : e+d=a*b := Nat.add_sub_of_le fit
  have exactI : (e : ℤ)+(d : ℤ)=(a : ℤ)*(b : ℤ) := by exact_mod_cast exact
  have sizeI : (a : ℤ)+(b : ℤ)=n := by exact_mod_cast size
  have shift : ((n-1 : Nat) : ℤ)=(n : ℤ)-1 := by exact_mod_cast (Int.ofNat_sub positive)
  have denseI : (((n-1 : Nat) : ℤ))*(((n-1 : Nat) : ℤ))+4<4*(e : ℤ) := by exact_mod_cast dense
  rw [shift,←sizeI] at denseI
  have more : (d : ℤ)+1<(b : ℤ) := by
    nlinarith only [denseI,exactI,sq_nonneg ((a : ℤ)-(b : ℤ)-1)]
  exact_mod_cast (show (d : ℤ)+2≤(b : ℤ) by omega)

theorem prescribed {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ u v,(relation G).Adj u v→part u≠part v)
    {x y : Fin n} (left : part x=c) (right : part y= !c)
    (ordered : (side part (!c)).card≤(side part c).card)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) :
    Nonempty ((relation G).SimplePath (2*(side part (!c)).card-1) x y) := by
  classical
  let H := relation G
  let L := side part c
  let R := side part (!c)
  let a := L.card
  let b := R.card
  have sum : a+b=n := size_sum part c
  have edges := oriented H part proper c
  rw [edge_count G] at edges
  change G.edgeCount+(∑ u∈L,(defects H part c u).card)=a*b at edges
  have fit : G.edgeCount≤a*b := Nat.le.intro edges
  have missing : a*b-G.edgeCount+2≤b := deficit (by have := x.isLt;omega) sum fit dense
  have bPos : 2≤b := by omega
  let m := b-1
  have size : m+1=b := Nat.sub_add_cancel (by omega)
  have xl : x∈L := (member part c x).mpr left
  have yr : y∈R := (member part (!c) y).mpr right
  obtain ⟨A,first,inL⟩ := rooted_subset L x xl (by change m+1≤a; rw [size];exact ordered)
  obtain ⟨B,last,inR⟩ := rooted_subset R y yr (Nat.le_of_eq size)
  have separate : Disjoint (Set.range A) (Set.range B) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,hit⟩
    have Lhere := (member part c _).mp (inL i)
    have Rhere := (member part (!c) _).mp (inR j)
    rw [hit,Lhere] at Rhere
    cases c <;> contradiction
  let F : (Fin (m+1)×Fin (m+1)) ↪ (Fin n×Fin n) :=
    ⟨fun ij=>(A ij.1,B ij.2),by
      intro u v eq
      exact Prod.ext (A.injective (congrArg (fun p : Fin n×Fin n=>p.1) eq))
        (B.injective (congrArg (fun p : Fin n×Fin n=>p.2) eq))⟩
  have incl : (absent G A B).map F⊆(brandtDeficit% Erdos556External.C13DefectPacking.missingPairs) H L R := by
    intro x hx
    obtain ⟨⟨i,j⟩,here,rfl⟩ := Finset.mem_map.mp hx
    have no : G.adj (A i) (B j)=false := (Finset.mem_filter.mp here).2
    apply (brandtDeficit% Erdos556External.C13DefectPacking.pair_spec).mpr
    exact ⟨inL i,inR j,fun edge=>Bool.false_ne_true (no.symm.trans edge)⟩
  have paid := Finset.card_le_card incl
  rw [Finset.card_map,(brandtDeficit% Erdos556External.C13DefectPacking.count_rows) H part c L] at paid
  have allowed : (absent G A B).card+1≤m := by dsimp only [m];omega
  have path := C13BrandtPrescribedBipartite.from_zero G A B separate allowed
  rw [first,last,show 2*m+1=2*b-1 by omega] at path
  exact path

#print axioms prescribed
end Erdos556External.C13BrandtBalancedRemainder
