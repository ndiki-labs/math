module
public meta import Lean.PrivateName
import all C64FivePermutation
import Lean

/-! Private Erdős #556 collaboration under Christian Hissibini.
In the five-edge detour, an almost complete support permits us to
move a heavy middle row to an excluded endpoint window. -/
namespace Erdos556External.C64ShortFiveWindow

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open scoped Classical BigOperators
universe u
set_option autoImplicit false

macro "five18Fact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem sum_six (f : Fin 6 → Nat) :
    (∑ i,f i) = f 0+f 1+f 2+f 3+f 4+f 5 := by
  have all : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide
  rw [all]
  simp only [Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),
    Finset.sum_singleton,Nat.add_assoc]

private theorem each {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 6) (i : Fin 6) :
    contacts Q (Q.vertex i)≤5 :=
  contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q i

private theorem edge_at_end {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 6) :
    G.Adj (Q.vertex 4) (Q.vertex 5) := Q.step (4 : Fin 5)

private theorem two_missing {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 6)
    {a b c d : Fin 6} (ab : a<b) (cd : c<d) (different : (a,b)≠(c,d))
    (first : ¬G.Adj (Q.vertex a) (Q.vertex b)) (second : ¬G.Adj (Q.vertex c) (Q.vertex d)) :
    fourSum (fun r=>contacts Q (firstRows Q 0 (by decide) r))≤18 := by
  classical
  have small (x y : Fin 6) (xy : x<y) (off : ¬G.Adj (Q.vertex x) (Q.vertex y)) : x.val<4 := by
    by_contra! large
    have x4 : x=4 := Fin.ext (by have := x.isLt;have := y.isLt;change x.val<y.val at xy;omega)
    have y5 : y=5 := Fin.ext (by have := y.isLt;change x.val<y.val at xy;omega)
    exact off (by simpa only [x4,y5] using edge_at_end Q)
  let A : Fin 4 × Fin 6 := (⟨a.val,small a b ab first⟩,b)
  let B : Fin 4 × Fin 6 := (⟨c.val,small c d cd second⟩,d)
  let W (i : Fin 4) : V := firstRows Q 0 (by decide) i
  let adjacent (t : Fin 4 × Fin 6) := G.Adj (W t.1) (Q.vertex t.2)
  let F := Finset.univ.filter adjacent
  let potential : Finset (Fin 4 × Fin 6) := Finset.univ.filter (fun t=>t.1.val≠t.2.val)
  have cardU : potential.card=20 := by decide
  have aOn : A∈potential := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.ne_of_lt ab⟩
  have bOn : B∈potential := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.ne_of_lt cd⟩
  have diff : B≠A := by
    intro eq
    apply different
    apply Prod.ext
    · exact Fin.ext (congrArg (fun t : Fin 4 × Fin 6 => t.1.val) eq.symm)
    · exact congrArg (fun t : Fin 4 × Fin 6 => t.2) eq.symm
  have offA : ¬adjacent A := fun e=>first (by simpa only [adjacent,W,A,firstRows,Nat.zero_add] using e)
  have offB : ¬adjacent B := fun e=>second (by simpa only [adjacent,W,B,firstRows,Nat.zero_add] using e)
  have stock : F⊆(potential.erase A).erase B := by
    intro z hz
    have edge := (Finset.mem_filter.mp hz).2
    have neA : z≠A := fun eq=>offA (eq ▸ edge)
    have neB : z≠B := fun eq=>offB (eq ▸ edge)
    apply Finset.mem_erase.mpr
    refine ⟨neB,Finset.mem_erase.mpr ⟨neA,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩⟩
    intro eq
    have same : (⟨z.1.val,by have := z.1.isLt;omega⟩ : Fin 6)=z.2 := Fin.ext eq
    apply G.irrefl
    have atLeft : W z.1=Q.vertex ⟨z.1.val,by have := z.1.isLt;omega⟩ := by
      simp only [W,firstRows,Nat.zero_add]
    change G.Adj (W z.1) (Q.vertex z.2) at edge
    rwa [atLeft,same] at edge
  have bound := Finset.card_le_card stock
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨diff,bOn⟩),Finset.card_erase_of_mem aOn,cardU] at bound
  have price := (five18Fact% Erdos556External.TwoPathExtension.filter_card) adjacent
  have exactPrice := (five18Fact% Erdos556External.TwoPathExtension.familyContacts_eq) Q W
  change Fintype.card {t // adjacent t}=F.card at price
  change Fintype.card {t // adjacent t}= _ at exactPrice
  rwa [←exactPrice,price]

private theorem forward_missing {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 6)
    (m : 19≤fourSum (fun r=>contacts Q (firstRows Q 0 (by decide) r))) :
    ∃ a b : Fin 6, ∀ i j : Fin 6, i≠j →
      ¬(i=a ∧ j=b) → ¬(i=b ∧ j=a) → G.Adj (Q.vertex i) (Q.vertex j) := by
  by_cases complete : ∀ i j : Fin 6, i≠j → G.Adj (Q.vertex i) (Q.vertex j)
  · exact ⟨0,5,fun i j distinct _ _=>complete i j distinct⟩
  push Not at complete
  obtain ⟨a,b,diff,off⟩ := complete
  have solve {a b : Fin 6} (ab : a<b) (off : ¬G.Adj (Q.vertex a) (Q.vertex b)) :
      ∀ (i j : Fin 6), i<j → ¬(i=a ∧ j=b) → G.Adj (Q.vertex i) (Q.vertex j) := by
    intro i j ij other
    by_contra absent
    have pair : (a,b)≠(i,j) := fun eq=>other ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
    have small := two_missing Q ab ij pair off absent
    omega
  have ordered {a b : Fin 6} (ab : a<b) (off : ¬G.Adj (Q.vertex a) (Q.vertex b)) :
      ∀ i j : Fin 6, i≠j → ¬(i=a ∧ j=b) → ¬(i=b ∧ j=a) → G.Adj (Q.vertex i) (Q.vertex j) := by
    intro i j neq notAB notBA
    rcases lt_or_gt_of_ne neq with ij|ji
    · exact solve ab off i j ij notAB
    · exact (solve ab off j i ji (fun h=>notBA h.symm)).symm
  rcases lt_or_gt_of_ne diff with ab|ba
  · exact ⟨a,b,ordered ab off⟩
  · exact ⟨b,a,ordered ba (fun e=>off e.symm)⟩

theorem balance {V : Type u} [Fintype V] {p : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (Q : Path G.Adj 6)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (noStandard : ¬Extends P)
    (pLong : 14≤p) :
    ∃ R : Path G.Adj 6,
      R.vertex 0=Q.vertex 0 ∧ R.vertex 5=Q.vertex 5 ∧
      (∀ i j,P.vertex i≠R.vertex j) ∧
      ∃ h : Nat,∃ room : h+3≤5,
        fourSum (fun r=>contacts P (firstRows R h room r))+
          fourSum (fun r=>contacts R (firstRows R h room r))≤p+22 := by
  classical
  let c (j : Fin 6) := contacts P (Q.vertex j)
  have pref : c 0+c 1+c 2+c 3≤p+4 := by
    let S := Q.window (D:=3) ⟨0,by decide⟩
    have bound := (five18Fact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _) => edge.symm) P S
      (fun i j=>by simpa only [S,Path.window,Nat.zero_add] using apart i ⟨j.val,by have := j.isLt;omega⟩)
      noStandard (firstRows Q 0 (by decide)) (fun j=>j) (fun _ _ eq=>eq) (fun _=>rfl)
    exact bound
  have stock (R : Path G.Adj 6) (h : Nat) (room : h+3≤5) :
      fourSum (fun r=>contacts R (firstRows R h room r))≤20 := by
    have bound (i : Fin 4) : contacts R (firstRows R h room i)≤5 :=
      each R ⟨h+i.val,by have := i.isLt;omega⟩
    have f0 := bound 0
    have f1 := bound 1
    have f2 := bound 2
    have f3 := bound 3
    simp only [fourSum]
    omega
  by_cases paid : fourSum (fun r=>contacts P (firstRows Q 0 (by decide) r))+
      fourSum (fun r=>contacts Q (firstRows Q 0 (by decide) r))≤p+22
  · exact ⟨Q,rfl,rfl,apart,0,by decide,paid⟩
  have before : fourSum (fun r=>contacts P (firstRows Q 0 (by decide) r))≤p+4 := pref
  have dense : 19≤fourSum (fun r=>contacts Q (firstRows Q 0 (by decide) r)) := by omega
  have budget (R : Path G.Adj 6) (fresh : ∀ i j,P.vertex i≠R.vertex j) :
      (∑ j : Fin 6,contacts P (R.vertex j))≤p+6 :=
    contacts_total G P R fresh noStandard
  have total := budget Q apart
  change (∑ j : Fin 6,c j)≤_ at total
  rw [sum_six] at total
  by_cases ends : 4≤c 0+c 5
  · refine ⟨Q,rfl,rfl,apart,1,by decide,?_⟩
    have cost := stock Q 1 (by decide)
    change c 1+c 2+c 3+c 4+fourSum (fun r=>contacts Q (firstRows Q 1 (by decide) r))≤p+22
    omega
  by_cases cheap : c 0+c 1+c 2+c 3+c 4+c 5≤p+2
  · have cost := stock Q 0 (by decide)
    change ¬(c 0+c 1+c 2+c 3+fourSum (fun r=>contacts Q (firstRows Q 0 (by decide) r))≤p+22) at paid
    omega
  have heavy : ∃ t : Fin 6, 0<t.val ∧ t.val<5 ∧ 4≤c t := by
    by_cases h1 : 4≤c 1
    · exact ⟨1,by decide,by decide,h1⟩
    by_cases h2 : 4≤c 2
    · exact ⟨2,by decide,by decide,h2⟩
    by_cases h3 : 4≤c 3
    · exact ⟨3,by decide,by decide,h3⟩
    exact ⟨4,by decide,by decide,by omega⟩
  obtain ⟨t,tLow,tHigh,heavy⟩ := heavy
  obtain ⟨x,y,allowed⟩ := forward_missing Q dense
  obtain ⟨f,start,finish,position,inj,avoid⟩ := C64FivePermutation.choose x y t tLow tHigh
  let R : Path G.Adj 6 :=
    ⟨Q.vertex ∘ f,Q.injective.comp inj,fun i=>allowed _ _
      (by
        intro eq
        have same := congrArg Fin.val (inj eq)
        change i.val=i.val+1 at same
        omega)
      (avoid i).1 (avoid i).2⟩
  have fresh (i : Fin (p+1)) (j : Fin 6) : P.vertex i≠R.vertex j := apart i (f j)
  have newStart : R.vertex 0=Q.vertex 0 := congrArg Q.vertex start
  have newEnd : R.vertex 5=Q.vertex 5 := congrArg Q.vertex finish
  let a (j : Fin 6) := contacts P (R.vertex j)
  have newBudget := budget R fresh
  change (∑ j : Fin 6,a j)≤_ at newBudget
  rw [sum_six] at newBudget
  rcases position with left|right
  · have loss : 4≤a 1 := by
      change 4≤c (f 1)
      rwa [left]
    have count := stock R 2 (by decide)
    refine ⟨R,newStart,newEnd,fresh,2,by decide,?_⟩
    change a 2+a 3+a 4+a 5+fourSum (fun r=>contacts R (firstRows R 2 (by decide) r))≤p+22
    omega
  · have loss : 4≤a 4 := by
      change 4≤c (f 4)
      rwa [right]
    have count := stock R 0 (by decide)
    refine ⟨R,newStart,newEnd,fresh,0,by decide,?_⟩
    change a 0+a 1+a 2+a 3+fourSum (fun r=>contacts R (firstRows R 0 (by decide) r))≤p+22
    omega

#print axioms balance

end Erdos556External.C64ShortFiveWindow
