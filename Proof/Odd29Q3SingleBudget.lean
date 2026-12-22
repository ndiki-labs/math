module
import all Odd29Q3Budget

namespace Erdos556External.Odd29Q3SingleBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open Odd29ContactRoutes Odd29BlockPartition Odd29Q3Budget Odd29Q3ContactData
open scoped BigOperators
set_option autoImplicit false
universe u

theorem chord02_pay {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (long : 10≤p) (has02 : G.Adj (Q.vertex 0) (Q.vertex 2)) :
    fourSum (fun i=>contacts P (Q.vertex i))≤p+3 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chord02.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    rcases e3 with ⟨rfl,rfl⟩
    exact has02
  have physical (i j : Fin 4) : adjacency chord02.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chord02.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  have four : ∀ start,(block G P Q.vertex start 4).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chord02 Q.vertex Q.injective apart physical noStandard
      chord02_valid4 chord02_bound4 start
  have five : ∀ start,(block G P Q.vertex start 5).card≤6 := by
    intro start
    simpa only [identity] using local_bound G P chord02 Q.vertex Q.injective apart physical noStandard
      chord02_valid5 chord02_bound5 start
  have paid := one_chord G P Q.vertex long four five
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,Nat.add_assoc] using paid

theorem chord03_pay {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (long : 10≤p) (has03 : G.Adj (Q.vertex 0) (Q.vertex 3)) :
    fourSum (fun i=>contacts P (Q.vertex i))≤p+3 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chord03.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    rcases e3 with ⟨rfl,rfl⟩
    exact has03
  have physical (i j : Fin 4) : adjacency chord03.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chord03.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  have four : ∀ start,(block G P Q.vertex start 4).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chord03 Q.vertex Q.injective apart physical noStandard
      chord03_valid4 chord03_bound4 start
  have five : ∀ start,(block G P Q.vertex start 5).card≤6 := by
    intro start
    have atMost : (block G P Q.vertex start 5).card≤4 := by
      simpa only [identity] using local_bound G P chord03 Q.vertex Q.injective apart physical noStandard
        chord03_valid5 chord03_bound5 start
    exact atMost.trans (by decide)
  have paid := one_chord G P Q.vertex long four five
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,Nat.add_assoc] using paid

theorem chord13_pay {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (long : 10≤p) (has13 : G.Adj (Q.vertex 1) (Q.vertex 3)) :
    fourSum (fun i=>contacts P (Q.vertex i))≤p+3 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chord13.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (1, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    rcases e3 with ⟨rfl,rfl⟩
    exact has13
  have physical (i j : Fin 4) : adjacency chord13.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chord13.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  have four : ∀ start,(block G P Q.vertex start 4).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chord13 Q.vertex Q.injective apart physical noStandard
      chord13_valid4 chord13_bound4 start
  have five : ∀ start,(block G P Q.vertex start 5).card≤6 := by
    intro start
    simpa only [identity] using local_bound G P chord13 Q.vertex Q.injective apart physical noStandard
      chord13_valid5 chord13_bound5 start
  have paid := one_chord G P Q.vertex long four five
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,Nat.add_assoc] using paid

theorem chords02_03_pay {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (long : 11≤p) (has02 : G.Adj (Q.vertex 0) (Q.vertex 2)) (has03 : G.Adj (Q.vertex 0) (Q.vertex 3)) :
    fourSum (fun i=>contacts P (Q.vertex i))≤p+1 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chords02_03.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2), (0, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3|e4
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    · rcases e3 with ⟨rfl,rfl⟩
      exact has02
    rcases e4 with ⟨rfl,rfl⟩
    exact has03
  have physical (i j : Fin 4) : adjacency chords02_03.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chords02_03.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  have four : ∀ start,(block G P Q.vertex start 4).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chords02_03 Q.vertex Q.injective apart physical noStandard
      chords02_03_valid4 chords02_03_bound4 start
  have five : ∀ start,(block G P Q.vertex start 5).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chords02_03 Q.vertex Q.injective apart physical noStandard
      chords02_03_valid5 chords02_03_bound5 start
  have paid := two_chords G P Q.vertex long four five
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,Nat.add_assoc] using paid

theorem chords02_13_pay {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (long : 11≤p) (has02 : G.Adj (Q.vertex 0) (Q.vertex 2)) (has13 : G.Adj (Q.vertex 1) (Q.vertex 3)) :
    fourSum (fun i=>contacts P (Q.vertex i))≤p+1 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chords02_13.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3|e4
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    · rcases e3 with ⟨rfl,rfl⟩
      exact has02
    rcases e4 with ⟨rfl,rfl⟩
    exact has13
  have physical (i j : Fin 4) : adjacency chords02_13.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chords02_13.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  have four : ∀ start,(block G P Q.vertex start 4).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chords02_13 Q.vertex Q.injective apart physical noStandard
      chords02_13_valid4 chords02_13_bound4 start
  have five : ∀ start,(block G P Q.vertex start 5).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chords02_13 Q.vertex Q.injective apart physical noStandard
      chords02_13_valid5 chords02_13_bound5 start
  have paid := two_chords G P Q.vertex long four five
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,Nat.add_assoc] using paid

theorem chords03_13_pay {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (long : 11≤p) (has03 : G.Adj (Q.vertex 0) (Q.vertex 3)) (has13 : G.Adj (Q.vertex 1) (Q.vertex 3)) :
    fourSum (fun i=>contacts P (Q.vertex i))≤p+1 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chords03_13.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3|e4
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    · rcases e3 with ⟨rfl,rfl⟩
      exact has03
    rcases e4 with ⟨rfl,rfl⟩
    exact has13
  have physical (i j : Fin 4) : adjacency chords03_13.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chords03_13.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  have four : ∀ start,(block G P Q.vertex start 4).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chords03_13 Q.vertex Q.injective apart physical noStandard
      chords03_13_valid4 chords03_13_bound4 start
  have five : ∀ start,(block G P Q.vertex start 5).card≤4 := by
    intro start
    simpa only [identity] using local_bound G P chords03_13 Q.vertex Q.injective apart physical noStandard
      chords03_13_valid5 chords03_13_bound5 start
  have paid := two_chords G P Q.vertex long four five
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,Nat.add_assoc] using paid

theorem chords02_03_window {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (has02 : G.Adj (Q.vertex 0) (Q.vertex 2)) (has03 : G.Adj (Q.vertex 0) (Q.vertex 3)) :
    ∀ start,(block G P Q.vertex start 5).card≤4 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chords02_03.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2), (0, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3|e4
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    · rcases e3 with ⟨rfl,rfl⟩
      exact has02
    rcases e4 with ⟨rfl,rfl⟩
    exact has03
  have physical (i j : Fin 4) : adjacency chords02_03.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chords02_03.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  intro start
  simpa only [identity] using local_bound G P chords02_03 Q.vertex Q.injective apart physical noStandard
    chords02_03_valid5 chords02_03_bound5 start

theorem chords02_13_window {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (has02 : G.Adj (Q.vertex 0) (Q.vertex 2)) (has13 : G.Adj (Q.vertex 1) (Q.vertex 3)) :
    ∀ start,(block G P Q.vertex start 5).card≤4 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chords02_13.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3|e4
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    · rcases e3 with ⟨rfl,rfl⟩
      exact has02
    rcases e4 with ⟨rfl,rfl⟩
    exact has13
  have physical (i j : Fin 4) : adjacency chords02_13.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chords02_13.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  intro start
  simpa only [identity] using local_bound G P chords02_13 Q.vertex Q.injective apart physical noStandard
    chords02_13_valid5 chords02_13_bound5 start

theorem chords03_13_window {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (has03 : G.Adj (Q.vertex 0) (Q.vertex 3)) (has13 : G.Adj (Q.vertex 1) (Q.vertex 3)) :
    ∀ start,(block G P Q.vertex start 5).card≤4 := by
  have directed (i j : Fin 4) (hit : (i,j)∈chords03_13.edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with e0|e1|e2|e3|e4
    · rcases e0 with ⟨rfl,rfl⟩
      exact Q.step 0
    · rcases e1 with ⟨rfl,rfl⟩
      exact Q.step 1
    · rcases e2 with ⟨rfl,rfl⟩
      exact Q.step 2
    · rcases e3 with ⟨rfl,rfl⟩
      exact has03
    rcases e4 with ⟨rfl,rfl⟩
    exact has13
  have physical (i j : Fin 4) : adjacency chords03_13.edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
    rintro (direct|reverse)
    · exact directed i j direct
    exact (directed j i reverse).symm
  have identity : Q.vertex ∘ chords03_13.rows=Q.vertex := by
    funext i
    fin_cases i <;> rfl
  intro start
  simpa only [identity] using local_bound G P chords03_13 Q.vertex Q.injective apart physical noStandard
    chords03_13_valid5 chords03_13_bound5 start

end Erdos556External.Odd29Q3SingleBudget
