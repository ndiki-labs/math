module
import all TeamC52Descent
import all TeamC72Trim
import all C13BrandtBalancedRemainder
import all RamseyC9.LongCycleSaturation

/-! Private Erdős #556 collaboration under Christian Hissibini. Find an
actual 26×26 cut with at most 24 missing edges and close the path of
length 51 on a retained edge. No approximation to the bipartition or
the induced graph enters the proof. -/
namespace Erdos556External.TeamC52Bipartite

open RamseyC9 ExteriorBlockReduction C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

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

private theorem side_capacity {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (c : Bool)
    (long : G.HasCycleAtLeast 53) : 26≤(side part c).card := by
  classical
  obtain ⟨len,lower,cycle,injective,rim⟩ := long
  let e (i : Fin 26) : Fin len := ⟨2*i.val,by have := i.isLt;omega⟩
  let o (i : Fin 26) : Fin len := ⟨2*i.val+1,by have := i.isLt;omega⟩
  have pair (i : Fin 26) : G.Adj (cycle (e i)) (cycle (o i)) := by
    have shift : cycleStep (e i) 1=o i := by
      apply Fin.ext
      change (2*i.val+1)%len=2*i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
    simpa only [shift] using rim (e i)
  let chosen (i : Fin 26) := if part (cycle (e i))=c then e i else o i
  let pick (i : Fin 26) := cycle (chosen i)
  have place (i : Fin 26) : part (pick i)=c := by
    unfold pick chosen
    split
    · assumption
    · rename_i wrong
      have opposite := proper _ _ (pair i)
      cases atEven : part (cycle (e i)) <;>
        cases atOdd : part (cycle (o i)) <;> cases c <;> simp_all
  have oneToOne : Function.Injective pick := by
    intro i j same
    have hit := congrArg Fin.val (injective same)
    unfold chosen at hit
    split at hit <;> split at hit <;> apply Fin.ext <;>
      dsimp only [e,o] at hit <;> omega
  have subset : (Finset.univ.image pick : Finset (Fin n))⊆side part c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (member part c _).mpr (place i)
  have count := Finset.card_le_card subset
  rwa [Finset.card_image_of_injective _ oneToOne,Finset.card_univ,Fintype.card_fin] at count

private noncomputable def boolean {n : Nat} (G : Graph n) : RamseyC12.Graph n := by
  classical
  refine ⟨fun x y=>decide (G.Adj x y),?_,?_⟩
  · intro x y
    by_cases edge : G.Adj x y
    · simp [edge,G.symmetric edge]
    · have reverse : ¬ G.Adj y x := fun h=>edge (G.symmetric h)
      simp [edge,reverse]
  · intro x
    simp [G.loopless x]

private theorem cycle_of_rectangle {n : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (xCount : X.card=26) (yCount : Y.card=26) (separate : Disjoint X Y)
    (budget : (TeamC72Trim.missing (boolean G).adj X Y).card+2≤26) :
    ContainsExact G 52 := by
  classical
  let H := boolean G
  change (TeamC72Trim.missing H.adj X Y).card+2≤26 at budget
  have present : ∃ x∈X,∃ y∈Y,G.Adj x y := by
    by_contra! none
    have allMissing : TeamC72Trim.missing H.adj X Y = X ×ˢ Y := by
      ext p
      simp only [TeamC72Trim.missing, Finset.mem_filter]
      constructor
      · exact And.left
      · intro cross
        obtain ⟨left,right⟩ := Finset.mem_product.mp cross
        have absent := none p.1 left p.2 right
        exact ⟨cross,by change decide (G.Adj p.1 p.2)=false; exact decide_eq_false absent⟩
    change (TeamC72Trim.missing H.adj X Y).card+2≤26 at budget
    rw [allMissing,Finset.card_product,xCount,yCount] at budget
    omega
  obtain ⟨x,hx,y,hy,edge⟩ := present
  obtain ⟨A,firstA,inX⟩ :=
    rooted_subset
      (k:=25) X x hx (by omega)
  obtain ⟨B,firstB,inY⟩ :=
    rooted_subset
      (k:=25) Y y hy (by omega)
  have outside : Disjoint (Set.range A) (Set.range B) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,same⟩
    exact Finset.disjoint_left.mp separate (inX i) (same ▸ inY j)
  let relabel : (Fin 26 × Fin 26) ↪ (Fin n × Fin n) :=
    ⟨fun xy=>(A xy.1,B xy.2),by
      intro p q hit
      exact Prod.ext (A.injective (congrArg Prod.fst hit)) (B.injective (congrArg Prod.snd hit))⟩
  have included : (C13BrandtPrescribedBipartite.absent H A B).map relabel ⊆
      TeamC72Trim.missing H.adj X Y := by
    intro p hp
    obtain ⟨⟨i,j⟩,missing,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨inX i,inY j⟩,(Finset.mem_filter.mp missing).2⟩
  have enough := Finset.card_le_card included
  rw [Finset.card_map] at enough
  obtain ⟨Q⟩ := C13BrandtPrescribedBipartite.from_zero H A B outside (by omega)
  have start : Q.vertex 0=x := Q.first.trans firstA
  have finish : Q.vertex (Fin.last 51)=y := Q.last.trans firstB
  let path : G.SimplePath 51 x y :=
    ⟨Q.vertex,Q.injective,start,finish,fun i=>of_decide_eq_true (Q.consecutive i)⟩
  exact ⟨path.vertex,path.injective,G.cycle_embedding_of_closed_path path (G.symmetric edge)⟩

theorem bipartite : TeamC52Descent.BipartiteInput := by
  classical
  intro n G lower _ dense split long
  obtain ⟨part,proper⟩ := split
  let A := side part false
  let B := side part true
  let H := boolean G
  have counts : (TeamC72Trim.missing H.adj A B).card =
      ∑ x∈A,(defects G part false x).card := by
    unfold TeamC72Trim.missing
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.sum_filter]
    have row : B.filter (fun y=>H.adj x y=false) = defects G part false x := by
      ext y
      simp [B,H,boolean,defects_spec]
    rw [row]
  have ledger := oriented G part proper false
  change G.edgeCount+(∑ x∈A,(defects G part false x).card)=A.card*B.card at ledger
  rw [←counts] at ledger
  have size : A.card+B.card=n := size_sum part false
  have deficit := TeamC72Trim.deficit (n:=n) (e:=G.edgeCount)
    (by omega) size (by omega) dense
  have left : 26≤A.card := side_capacity G part proper false long
  have right : 26≤B.card := side_capacity G part proper true long
  obtain ⟨X,subX,Y,subY,xCount,yCount,window⟩ :=
    TeamC72Trim.trim H.adj A B 26 (by decide) left right (by omega)
  have disjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    exact Bool.false_ne_true (((member part false _).mp (subX hx)).symm.trans
      ((member part true _).mp (subY hy)))
  exact cycle_of_rectangle G X Y xCount yCount disjoint window

theorem exceptional_cap (hamiltonian : TeamC52Descent.HamiltonianInput)
    (G : Graph 103) (absent : ¬ ContainsExact G 52) : G.edgeCount≤2602 :=
  TeamC52Descent.exceptional_cap hamiltonian bipartite G absent

#print axioms bipartite
#print axioms exceptional_cap

end Erdos556External.TeamC52Bipartite
