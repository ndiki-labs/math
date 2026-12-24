module
import all Init.Data.List.SplitOn.Basic
import all RamseyC11.AlternatingCore.Part01
import all RamseyC9.BrandtNine
import all RamseyC11.BlockBounds.Part01
import all RamseyC9.MinimalDensity

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false

def degreeGapRows (n : Nat) (hn : 0<n) (data : List Nat) :
    List (List (Fin n × Fin n)) :=
  (data.splitOn 0).filterMap fun xs =>
    if xs.isEmpty then none
    else some (xs.map fun e => (⟨(e-1)/n%n,Nat.mod_lt _ hn⟩,⟨(e-1)%n,Nat.mod_lt _ hn⟩))

def remainingGap (excluded : List Nat) (e : Fin n × Fin n) : Bool :=
  !(excluded.contains (chordGap e))

def checkGapEliminations (n floor : Nat) (hn : 0<n) (excluded : List Nat) :
    List (Nat × List Nat) → Bool
  | [] => (List.range (n/2+1)).all fun j =>
      if 2≤j ∧ j≠10 ∧ (n%2=1 ∨ j%2=0) then excluded.contains j else true
  | (j,data)::rest =>
    if hj : j<n then
      let root : Fin n × Fin n := (⟨0,hn⟩,⟨j,hj⟩)
      let rows := degreeGapRows n hn data
      packedRimCheck root (remainingGap excluded) rows &&
      decide (packedRimBound root (remainingGap excluded) rows < floor) &&
      checkGapEliminations n floor hn (j::excluded) rest
    else false

private def AllGapsAbsent (n floor : Nat) (excluded : List Nat) : Prop :=
  ∀ (G : Graph n), floor≤G.edgeCount → (∀ i, G.Adj i (cycleStep i 1)) →
    ¬ContainsC11 G → ∀ e : Fin n × Fin n, e.1<e.2 →
    G.Adj e.1 e.2 → remainingGap excluded e = true

theorem checkGapEliminations_sound (n floor : Nat) (lo : 12≤n) (hn : 0<n)
    (excluded : List Nat) (data : List (Nat × List Nat))
    (known : AllGapsAbsent n floor excluded)
    (check : checkGapEliminations n floor hn excluded data = true)
    (G : Graph n) (dense : floor≤G.edgeCount) (rim : ∀ i, G.Adj i (cycleStep i 1))
    (avoid : ¬ ContainsC11 G) (e : Fin n×Fin n) (ordered : e.1<e.2) (edge : G.Adj e.1 e.2)
    (long : 2≤chordGap e) (noTen : chordGap e≠10) (par : n%2=1 ∨ chordGap e%2=0) : False := by
  induction data generalizing excluded with
  | nil =>
    have within := (chordGap_basic ordered).2.1
    have yes := List.all_eq_true.mp check (chordGap e) (List.mem_range.mpr (by omega))
    rw [ite_eq_left ⟨long,noTen,par⟩] at yes
    have no := known G dense rim avoid e ordered edge
    exact (by simpa [remainingGap] using no : chordGap e ∉ excluded) (List.contains_iff_mem.mp yes)
  | cons step rest ih =>
    obtain ⟨j,rows⟩ := step
    rw [checkGapEliminations] at check
    split at check
    · rename_i hj
      obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨packed,bound⟩ := Bool.and_eq_true_iff.mp first
      apply ih (j::excluded) _ tail
      intro H denseH rimH avoidH pair orderH edgeH
      have before := known H denseH rimH avoidH pair orderH edgeH
      by_cases eq : chordGap pair=j
      · exfalso
        obtain ⟨labels,li,lr,b,gap,root⟩ := rotate_tail_edge lo rimH orderH edgeH
        let K := H.induced labels
        have inc : floor≤K.edgeCount := by
          change floor≤(H.induced labels).edgeCount
          rwa [Graph.edgeCount_of_spanning_labels H labels li]
        have no : ¬ContainsC11 K := fun c => avoidH (containsC11_of_induced labels li c)
        have rootK : K.Adj ⟨0,hn⟩ ⟨j,hj⟩ := by
          change H.Adj (labels ⟨0,hn⟩) (labels ⟨j,hj⟩)
          have beq : b=(⟨j,hj⟩ : Fin n) := Fin.ext (gap.trans eq)
          rwa [beq] at root
        have cap := edgeCount_le_packedRimBound (G:=K) lo lr no
          (⟨0,hn⟩,⟨j,hj⟩) (remainingGap excluded) (degreeGapRows n hn rows)
          rootK packed (known K inc lr no)
        exact Nat.not_lt_of_ge (Nat.le_trans inc cap) (of_decide_eq_true bound)
      · simpa [remainingGap,eq] using before
    · contradiction

theorem bipartite_of_certified_dense_rim {G : Graph n}
    (lo : 12≤n) {floor : Nat} (above : (edgePairs n).countP rimPair < floor) (data : List (Nat × List Nat))
    (checked : checkGapEliminations n floor (by omega) [] data = true)
    (cycle : Fin n→Fin n) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (dense : floor≤G.edgeCount) (avoid : ¬ContainsC11 G) : G.Bipartite := by
  classical
  have noGap {H : Graph n} (room : floor≤H.edgeCount) (rimH : ∀ i, H.Adj i (cycleStep i 1))
      (no : ¬ContainsC11 H) (e : Fin n × Fin n) (order : e.1<e.2)
      (edge : H.Adj e.1 e.2) (big : 2≤chordGap e) (same : n%2=1 ∨ chordGap e%2=0) : False := by
    have notTen : chordGap e≠10 := by
      intro ten
      obtain ⟨labels,li,lr,j,eq,root⟩ := rotate_tail_edge lo rimH order edge
      let K := H.induced labels
      have noK : ¬ContainsC11 K := fun c => no (containsC11_of_induced labels li c)
      exact (rim_chord_gap lo lr noK root).1 (eq.trans ten)
    exact checkGapEliminations_sound n floor lo (by omega) [] data
      (by simp [AllGapsAbsent,remainingGap]) checked H room rimH no e order edge big notTen same
  by_cases even : n%2=0
  · apply Classical.byContradiction
    intro non
    obtain ⟨labels,li,lr,j,jlo,jhi,jparity,adj⟩ :=
      Graph.normalized_hamiltonian_cycle (G:=G) (by omega) even non cycle inj rim
    let H := G.induced labels
    have room : floor≤H.edgeCount := by
      change floor≤(G.induced labels).edgeCount
      rwa [Graph.edgeCount_of_spanning_labels G labels li]
    have eq : chordGap (⟨0,by omega⟩,j) = j.val := by
      change min (j.val-0) (n-(j.val-0))=j.val
      rw [Nat.sub_zero,Nat.min_eq_left (by omega)]
    exact noGap room lr (fun c => avoid (containsC11_of_induced labels li c))
      (⟨0,by omega⟩,j) (show 0<j.val from by omega) adj (by rwa [eq]) (Or.inr (by rwa [eq]))
  · exfalso
    let H := G.induced cycle
    have room : floor≤H.edgeCount := by
      change floor≤(G.induced cycle).edgeCount
      rwa [Graph.edgeCount_of_spanning_labels G cycle inj]
    have no : ¬ContainsC11 H := fun c => avoid (containsC11_of_induced cycle inj c)
    have zero : (chordPairs n).countP (fun e => decide (H.Adj e.1 e.2))=0 := by
      apply List.countP_eq_zero.mpr
      intro e mem edge
      obtain ⟨base,notRim⟩ := List.mem_filter.mp mem
      obtain ⟨a,_,inRow⟩ := List.mem_flatMap.mp base
      obtain ⟨b,valid,rfl⟩ := List.mem_map.mp inRow
      have order : a<b := of_decide_eq_true (List.mem_filter.mp valid).2
      have gap := (chordGap_basic (e:=(a,b)) order).1
      have big : 2≤chordGap (a,b) := by
        by_cases small : 2≤chordGap (a,b)
        · exact small
        have one : chordGap (a,b)=1 := by omega
        have aLt : a.val<b.val := order
        have hit : rimPair (a,b)=true := by
          apply decide_eq_true
          change cycleStep a 1=b ∨ cycleStep b 1=a
          change min (b.val-a.val) (n-(b.val-a.val))=1 at one
          have aBound := a.isLt
          have bBound := b.isLt
          by_cases near : b.val-a.val≤n-(b.val-a.val)
          · rw [Nat.min_eq_left near] at one
            left
            apply Fin.ext
            change (a.val+1)%n=b.val
            rw [show a.val+1=b.val by omega,Nat.mod_eq_of_lt b.isLt]
          · rw [Nat.min_eq_right (by omega)] at one
            right
            apply Fin.ext
            change (b.val+1)%n=a.val
            rw [show b.val+1=a.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]
        simp [hit] at notRim
      exact noGap room rim no (a,b) order (of_decide_eq_true edge) big (Or.inl (by omega))
    have count := Graph.edgeCount_of_rim_and_chords (G:=H) lo rim no
    omega


theorem checkGapEliminations_step {n floor : Nat} (hn : 0<n)
    (excluded : List Nat) (j : Nat) (hj : j<n) (data : List Nat)
    (rest : List (Nat × List Nat))
    (ok : packedRimCheck (⟨0,hn⟩,⟨j,hj⟩) (remainingGap excluded) (degreeGapRows n hn data) = true)
    (bound : packedRimBound (⟨0,hn⟩,⟨j,hj⟩) (remainingGap excluded) (degreeGapRows n hn data) < floor)
    (complete : checkGapEliminations n floor hn (j::excluded) rest = true) :
    checkGapEliminations n floor hn excluded ((j,data)::rest) = true := by
  simp [checkGapEliminations,hj,ok,bound,complete]

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords23_3 : List Nat := [
  483, 298, 157, 0, 460, 297, 178, 0, 459, 274, 133, 0, 437, 296, 177, 0, 436, 273, 154, 0, 435, 250,
  109, 0, 414, 295, 176, 0, 413, 272, 153, 0, 412, 253, 112, 0, 411, 226, 85, 0, 391, 294, 175, 0,
  390, 271, 152, 0, 389, 248, 129, 0, 388, 229, 88, 0, 387, 202, 61, 0, 368, 293, 0, 367, 270, 151,
  0, 366, 247, 128, 0, 365, 224, 105, 0, 364, 205, 130, 0, 363, 63, 0, 345, 292, 0, 344, 269, 0,
  343, 246, 127, 0, 342, 223, 104, 0, 341, 200, 81, 0, 340, 181, 106, 0, 339, 39, 0, 322, 291, 0,
  321, 268, 0, 320, 245, 0, 319, 222, 103, 0, 318, 207, 0, 317, 37, 0, 316, 82, 0, 315, 15, 0,
  267, 60, 0, 249, 196, 33, 0, 243, 58, 0, 225, 172, 55, 0, 221, 80, 0, 219, 36, 0, 201, 148,
  0, 199, 184, 16, 0, 198, 183, 0, 197, 56, 0, 195, 12, 0, 174, 159, 0, 173, 32, 0, 161, 125,
  0, 160, 126, 17, 0, 150, 135, 31, 0, 149, 54, 0, 138, 102, 0, 137, 101, 0, 136, 100, 0, 115,
  79, 64, 0, 114, 78, 0, 113, 77, 0, 111, 75, 0, 92, 34, 0, 90, 10, 0, 89, 53, 0, 87,
  51, 0, 67, 9, 0, 66, 30, 0, 65, 29, 0, 52, 42, 0, 44, 8, 0, 43, 7, 0, 41, 5,
  0]

theorem row23_3 :
    packedRimCheck ((0 : Fin 23),3) (remainingGap []) (degreeGapRows 23 (by decide) gapWords23_3) = true ∧
    packedRimBound ((0 : Fin 23),3) (remainingGap []) (degreeGapRows 23 (by decide) gapWords23_3) < densityBound 23+1 := by
  decide +kernel

def gapWords23_4 : List Nat := [
  483, 298, 157, 0, 459, 276, 133, 0, 437, 296, 137, 128, 0, 435, 252, 109, 0, 414, 295, 154, 0, 413,
  272, 113, 104, 0, 411, 228, 42, 0, 391, 294, 153, 81, 0, 390, 271, 130, 0, 389, 248, 89, 0, 387,
  204, 64, 0, 368, 293, 152, 0, 367, 270, 129, 0, 366, 247, 106, 88, 0, 365, 224, 65, 0, 363, 180,
  61, 0, 345, 246, 127, 0, 344, 269, 0, 343, 222, 87, 0, 342, 223, 82, 0, 341, 200, 60, 0, 339,
  156, 84, 0, 322, 291, 132, 0, 321, 202, 103, 0, 320, 245, 39, 0, 319, 198, 57, 0, 318, 207, 0,
  317, 176, 17, 0, 315, 108, 0, 297, 178, 19, 0, 274, 243, 37, 0, 273, 174, 56, 0, 267, 15, 0,
  253, 195, 0, 250, 219, 0, 249, 150, 78, 0, 229, 171, 0, 226, 173, 55, 0, 225, 138, 40, 0, 205,
  147, 0, 201, 126, 18, 0, 199, 184, 16, 0, 197, 34, 0, 183, 125, 0, 181, 123, 0, 177, 114, 0,
  175, 160, 33, 0, 161, 20, 0, 159, 101, 0, 151, 136, 79, 0, 149, 77, 0, 135, 102, 0, 115, 13,
  0, 112, 54, 0, 111, 75, 0, 105, 90, 0, 99, 12, 0, 91, 32, 0, 68, 10, 0, 67, 31, 0,
  66, 30, 0, 44, 8, 0, 43, 7, 0]

theorem row23_4 :
    packedRimCheck ((0 : Fin 23),4) (remainingGap [3]) (degreeGapRows 23 (by decide) gapWords23_4) = true ∧
    packedRimBound ((0 : Fin 23),4) (remainingGap [3]) (degreeGapRows 23 (by decide) gapWords23_4) < densityBound 23+1 := by
  decide +kernel

def gapWords23_5 : List Nat := [
  483, 297, 177, 0, 459, 276, 201, 0, 435, 252, 133, 0, 414, 295, 198, 0, 411, 228, 153, 0, 391, 294,
  183, 0, 390, 271, 174, 0, 387, 204, 129, 0, 368, 270, 128, 0, 367, 248, 113, 0, 366, 247, 150, 0,
  363, 180, 109, 0, 345, 291, 0, 344, 246, 159, 0, 343, 224, 105, 0, 342, 223, 126, 0, 339, 156, 0,
  321, 267, 0, 320, 222, 135, 0, 319, 200, 41, 0, 318, 207, 176, 0, 315, 132, 13, 0, 296, 199, 106,
  0, 273, 219, 0, 272, 175, 104, 0, 253, 195, 0, 249, 171, 16, 0, 243, 84, 0, 229, 147, 0, 225,
  138, 0, 205, 152, 33, 0, 184, 89, 58, 0, 181, 127, 40, 0, 161, 112, 0, 160, 151, 102, 0, 157,
  114, 12, 0, 137, 79, 0, 136, 85, 34, 0, 123, 82, 0, 115, 88, 57, 0, 111, 80, 0, 99, 87,
  60, 0, 91, 55, 0, 90, 63, 54, 0, 78, 66, 39, 0, 75, 36, 0, 67, 31, 0, 65, 56, 0,
  61, 46, 10, 0, 43, 7, 0, 32, 17, 0, 18, 9, 0]

theorem row23_5 :
    packedRimCheck ((0 : Fin 23),5) (remainingGap [4, 3]) (degreeGapRows 23 (by decide) gapWords23_5) = true ∧
    packedRimBound ((0 : Fin 23),5) (remainingGap [4, 3]) (degreeGapRows 23 (by decide) gapWords23_5) < densityBound 23+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords23_6 : List Nat := [
  483, 320, 157, 0, 459, 296, 133, 0, 435, 276, 152, 0, 411, 252, 111, 0, 391, 272, 129, 66, 0, 387,
  228, 0, 368, 315, 156, 37, 0, 367, 248, 89, 0, 363, 204, 85, 0, 344, 291, 132, 0, 343, 224, 105,
  0, 339, 180, 61, 0, 322, 247, 88, 57, 0, 319, 200, 81, 0, 298, 267, 108, 0, 295, 184, 136, 0,
  274, 243, 84, 0, 271, 160, 63, 0, 253, 195, 36, 0, 250, 219, 0, 229, 176, 137, 32, 0, 226, 151,
  112, 0, 223, 64, 33, 0, 207, 171, 127, 0, 205, 147, 39, 0, 202, 123, 12, 0, 199, 80, 0, 183,
  135, 0, 181, 128, 0, 178, 130, 0, 175, 103, 40, 0, 161, 42, 0, 159, 106, 0, 154, 90, 0, 138,
  58, 0, 114, 56, 17, 0, 113, 55, 0, 79, 15, 0, 46, 10, 0, 34, 8, 0, 22, 13, 0, 18,
  9, 0]

theorem row23_6 :
    packedRimCheck ((0 : Fin 23),6) (remainingGap [5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_6) = true ∧
    packedRimBound ((0 : Fin 23),6) (remainingGap [5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_6) < densityBound 23+1 := by
  decide +kernel

def gapWords23_7 : List Nat := [
  483, 321, 181, 0, 459, 297, 85, 0, 435, 276, 157, 0, 411, 252, 133, 0, 387, 228, 153, 0, 363, 204,
  63, 0, 345, 315, 37, 0, 339, 180, 0, 322, 291, 0, 298, 267, 156, 0, 274, 243, 128, 0, 273, 177,
  112, 0, 253, 201, 171, 0, 250, 219, 60, 0, 249, 152, 0, 229, 160, 129, 0, 226, 195, 36, 0, 225,
  147, 108, 0, 207, 136, 0, 205, 130, 99, 0, 202, 135, 0, 184, 159, 0, 183, 81, 0, 178, 113, 57,
  0, 161, 64, 33, 0, 137, 106, 0, 123, 109, 84, 0, 111, 80, 0, 104, 89, 46, 0, 87, 75, 12,
  0, 82, 51, 0, 65, 56, 0, 58, 27, 0, 41, 32, 0, 40, 15, 0, 34, 13, 0]

theorem row23_7 :
    packedRimCheck ((0 : Fin 23),7) (remainingGap [6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_7) = true ∧
    packedRimBound ((0 : Fin 23),7) (remainingGap [6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_7) < densityBound 23+1 := by
  decide +kernel

def gapWords23_8 : List Nat := [
  483, 298, 157, 0, 459, 276, 0, 435, 252, 112, 88, 0, 411, 228, 109, 0, 387, 204, 180, 156, 132, 0,
  363, 178, 154, 0, 345, 250, 82, 60, 0, 339, 63, 39, 0, 322, 291, 85, 0, 321, 226, 136, 0, 315,
  130, 108, 0, 297, 202, 0, 274, 243, 129, 0, 273, 135, 87, 15, 0, 267, 105, 0, 253, 195, 171, 0,
  249, 81, 37, 0, 229, 183, 159, 0, 225, 57, 13, 0, 219, 36, 12, 0, 207, 61, 22, 0, 205, 181,
  123, 0, 201, 153, 33, 0, 184, 160, 64, 16, 0, 58, 34, 10, 0]

theorem row23_8 :
    packedRimCheck ((0 : Fin 23),8) (remainingGap [7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_8) = true ∧
    packedRimBound ((0 : Fin 23),8) (remainingGap [7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_8) < densityBound 23+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords23_9 : List Nat := [
  483, 298, 157, 0, 459, 276, 0, 435, 252, 135, 0, 411, 228, 133, 0, 387, 204, 109, 0, 363, 180, 61,
  0, 339, 154, 13, 0, 322, 291, 132, 0, 315, 130, 0, 274, 243, 84, 0, 267, 108, 0, 253, 171, 0,
  250, 219, 60, 0, 229, 147, 0, 226, 181, 0, 207, 39, 0, 205, 123, 0, 202, 34, 0, 183, 37, 0,
  159, 106, 0, 111, 99, 36, 0, 87, 51, 12, 0, 82, 15, 0, 58, 27, 0]

theorem row23_9 :
    packedRimCheck ((0 : Fin 23),9) (remainingGap [8, 7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_9) = true ∧
    packedRimBound ((0 : Fin 23),9) (remainingGap [8, 7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_9) < densityBound 23+1 := by
  decide +kernel

def gapWords23_11 : List Nat := [
  483, 435, 387, 339, 291, 276, 0, 459, 411, 363, 315, 267, 252, 0, 253, 156, 0, 243, 228, 60, 0, 229,
  132, 0, 205, 108, 46, 0, 204, 85, 0, 181, 84, 0, 157, 22, 0, 133, 36, 0]

theorem row23_11 :
    packedRimCheck ((0 : Fin 23),11) (remainingGap [9, 8, 7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_11) = true ∧
    packedRimBound ((0 : Fin 23),11) (remainingGap [9, 8, 7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_11) < densityBound 23+1 := by
  decide +kernel

def gapWords23_2 : List Nat := [
]

theorem row23_2 :
    packedRimCheck ((0 : Fin 23),2) (remainingGap [11, 9, 8, 7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_2) = true ∧
    packedRimBound ((0 : Fin 23),2) (remainingGap [11, 9, 8, 7, 6, 5, 4, 3]) (degreeGapRows 23 (by decide) gapWords23_2) < densityBound 23+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords24_2 : List Nat := [
  528, 335, 188, 0, 504, 334, 187, 0, 503, 312, 113, 0, 480, 333, 167, 112, 0, 479, 309, 162, 0, 478,
  287, 163, 0, 456, 332, 185, 0, 455, 308, 142, 87, 0, 454, 288, 141, 0, 453, 262, 138, 0, 432, 331,
  184, 60, 0, 431, 307, 160, 0, 430, 283, 117, 62, 0, 429, 263, 116, 0, 428, 237, 0, 408, 330, 183,
  0, 407, 306, 159, 0, 406, 282, 135, 0, 405, 258, 92, 0, 404, 238, 137, 0, 403, 212, 88, 0, 384,
  329, 0, 383, 305, 158, 0, 382, 281, 134, 0, 381, 257, 110, 0, 380, 233, 67, 0, 379, 213, 66, 0,
  378, 63, 0, 360, 328, 0, 359, 304, 0, 358, 280, 133, 0, 357, 256, 109, 0, 356, 232, 85, 0, 355,
  208, 38, 0, 354, 39, 0, 353, 16, 0, 310, 278, 0, 285, 253, 0, 284, 229, 0, 260, 228, 37, 0,
  259, 204, 34, 0, 255, 108, 0, 254, 84, 0, 235, 203, 13, 0, 234, 179, 33, 0, 231, 107, 0, 230,
  83, 0, 216, 207, 17, 0, 210, 178, 0, 209, 168, 131, 0, 206, 82, 0, 205, 58, 0, 192, 155, 0,
  191, 182, 0, 181, 57, 0, 180, 14, 0, 166, 157, 0, 156, 32, 0, 144, 106, 0, 143, 105, 0, 132,
  91, 7, 0, 120, 59, 43, 0, 119, 81, 0, 118, 80, 0, 96, 42, 0, 94, 56, 0, 93, 55, 0,
  71, 10, 0, 70, 9, 0, 69, 31, 0, 68, 30, 0, 46, 8, 0, 44, 6, 0]

theorem row24_2 :
    packedRimCheck ((0 : Fin 24),2) (remainingGap []) (degreeGapRows 24 (by decide) gapWords24_2) = true ∧
    packedRimBound ((0 : Fin 24),2) (remainingGap []) (degreeGapRows 24 (by decide) gapWords24_2) < densityBound 24+1 := by
  decide +kernel

def gapWords24_4 : List Nat := [
  504, 334, 210, 0, 480, 333, 209, 0, 479, 309, 185, 87, 0, 456, 332, 208, 0, 455, 308, 184, 0, 454,
  288, 138, 0, 432, 331, 207, 0, 431, 307, 183, 85, 0, 430, 283, 159, 0, 429, 263, 113, 0, 408, 330,
  189, 134, 0, 407, 306, 182, 0, 406, 282, 158, 0, 405, 264, 163, 0, 404, 238, 160, 91, 0, 384, 329,
  188, 0, 383, 305, 164, 109, 0, 382, 281, 157, 0, 381, 257, 133, 0, 380, 239, 63, 0, 379, 213, 135,
  0, 360, 279, 0, 359, 304, 0, 358, 280, 139, 0, 357, 256, 132, 0, 356, 232, 108, 42, 0, 355, 214,
  18, 0, 354, 110, 0, 335, 254, 0, 310, 255, 114, 0, 285, 230, 17, 0, 284, 229, 62, 0, 260, 205,
  84, 0, 259, 204, 58, 0, 258, 192, 131, 0, 235, 180, 82, 0, 234, 179, 0, 233, 167, 106, 0, 231,
  107, 41, 0, 216, 181, 0, 206, 64, 35, 0, 191, 156, 0, 168, 130, 0, 166, 105, 0, 155, 80, 39,
  0, 154, 88, 0, 144, 92, 0, 143, 59, 0, 142, 104, 0, 141, 81, 0, 129, 38, 0, 120, 19, 0,
  119, 12, 0, 118, 57, 0, 117, 79, 13, 0, 116, 55, 0, 96, 67, 0, 95, 34, 0, 94, 56, 0,
  93, 32, 0, 71, 33, 0, 70, 16, 0, 69, 31, 0, 68, 30, 0, 47, 9, 0, 46, 8, 0, 45,
  7, 0, 44, 6, 0]

theorem row24_4 :
    packedRimCheck ((0 : Fin 24),4) (remainingGap [2]) (degreeGapRows 24 (by decide) gapWords24_4) = true ∧
    packedRimBound ((0 : Fin 24),4) (remainingGap [2]) (degreeGapRows 24 (by decide) gapWords24_4) < densityBound 24+1 := by
  decide +kernel

def gapWords24_6 : List Nat := [
  504, 334, 233, 112, 0, 479, 309, 208, 0, 456, 332, 231, 110, 0, 454, 288, 163, 0, 432, 331, 135, 0,
  431, 307, 206, 0, 429, 263, 116, 0, 408, 329, 238, 159, 0, 407, 306, 0, 406, 282, 181, 66, 0, 404,
  234, 113, 0, 384, 283, 167, 158, 0, 383, 304, 213, 0, 382, 281, 0, 381, 257, 156, 0, 379, 209, 0,
  359, 258, 22, 0, 358, 279, 188, 64, 0, 357, 256, 132, 0, 356, 232, 0, 354, 184, 138, 0, 333, 254,
  88, 0, 312, 187, 104, 0, 308, 229, 63, 0, 287, 162, 95, 35, 0, 284, 183, 92, 83, 0, 264, 157,
  56, 0, 262, 207, 109, 0, 259, 204, 0, 239, 143, 33, 0, 237, 182, 141, 81, 0, 216, 118, 17, 0,
  214, 133, 120, 0, 212, 179, 13, 0, 192, 154, 0, 191, 107, 41, 0, 189, 139, 0, 168, 84, 0, 166,
  134, 82, 0, 164, 87, 0, 144, 117, 0, 142, 58, 0, 129, 93, 38, 0, 119, 67, 12, 0, 106, 70,
  0, 94, 59, 0, 89, 79, 0, 72, 37, 0, 69, 60, 8, 0, 57, 44, 0, 54, 43, 0, 47, 20,
  0, 42, 32, 0, 34, 18, 0, 19, 10, 0]

theorem row24_6 :
    packedRimCheck ((0 : Fin 24),6) (remainingGap [4, 2]) (degreeGapRows 24 (by decide) gapWords24_6) = true ∧
    packedRimBound ((0 : Fin 24),6) (remainingGap [4, 2]) (degreeGapRows 24 (by decide) gapWords24_6) < densityBound 24+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords24_8 : List Nat := [
  504, 381, 281, 137, 45, 0, 479, 356, 256, 160, 68, 0, 456, 379, 263, 0, 454, 331, 231, 183, 91, 0,
  431, 354, 238, 0, 429, 306, 206, 114, 0, 406, 329, 213, 138, 0, 404, 288, 234, 0, 384, 284, 168, 0,
  360, 260, 164, 131, 39, 0, 359, 304, 188, 163, 113, 88, 0, 335, 235, 187, 154, 62, 0, 334, 279, 135,
  112, 89, 66, 43, 20, 0, 312, 212, 120, 37, 0, 310, 210, 118, 95, 72, 0, 309, 254, 108, 0, 287,
  209, 143, 134, 0, 285, 184, 109, 0, 264, 117, 85, 0, 262, 166, 158, 83, 0, 259, 204, 181, 0, 239,
  191, 141, 58, 0, 237, 189, 106, 14, 0, 229, 63, 38, 13, 0, 216, 92, 17, 0, 214, 159, 84, 0,
  192, 167, 142, 67, 59, 34, 0, 60, 35, 10, 0, 42, 33, 0]

theorem row24_8 :
    packedRimCheck ((0 : Fin 24),8) (remainingGap [6, 4, 2]) (degreeGapRows 24 (by decide) gapWords24_8) = true ∧
    packedRimBound ((0 : Fin 24),8) (remainingGap [6, 4, 2]) (degreeGapRows 24 (by decide) gapWords24_8) < densityBound 24+1 := by
  decide +kernel

def gapWords24_12 : List Nat := [
  456, 406, 254, 0, 431, 381, 231, 0, 408, 358, 0, 383, 356, 118, 0, 360, 333, 0, 335, 308, 0, 331,
  279, 138, 0, 312, 216, 0, 310, 214, 0, 306, 210, 0, 288, 256, 135, 0, 287, 283, 141, 0, 285, 181,
  139, 0, 264, 260, 0, 263, 208, 87, 0, 262, 233, 63, 0, 239, 185, 43, 0, 238, 131, 47, 0, 237,
  158, 116, 0, 213, 112, 0, 191, 187, 0, 188, 156, 0, 168, 164, 0, 163, 108, 0, 162, 133, 0, 113,
  81, 0, 110, 58, 0, 106, 93, 0, 95, 66, 0, 89, 85, 0, 88, 72, 0, 83, 56, 0, 70, 41,
  0, 64, 31, 0, 62, 33, 0, 60, 10, 0, 39, 8, 0, 38, 6, 0]

theorem row24_12 :
    packedRimCheck ((0 : Fin 24),12) (remainingGap [8, 6, 4, 2]) (degreeGapRows 24 (by decide) gapWords24_12) = true ∧
    packedRimBound ((0 : Fin 24),12) (remainingGap [8, 6, 4, 2]) (degreeGapRows 24 (by decide) gapWords24_12) < densityBound 24+1 := by
  decide +kernel

def gapWords25_2 : List Nat := [
  575, 374, 118, 0, 550, 373, 196, 0, 549, 350, 173, 0, 525, 372, 195, 0, 524, 347, 170, 0, 523, 324,
  147, 0, 500, 371, 194, 0, 499, 346, 169, 0, 498, 325, 117, 0, 497, 298, 121, 41, 0, 475, 370, 38,
  0, 474, 345, 168, 0, 473, 320, 143, 39, 0, 472, 299, 92, 0, 471, 272, 95, 0, 450, 369, 192, 0,
  449, 344, 0, 448, 319, 142, 0, 447, 300, 116, 0, 446, 273, 66, 0, 445, 246, 69, 0, 425, 368, 191,
  0, 424, 343, 166, 0, 423, 318, 0, 422, 293, 0, 421, 274, 91, 0, 420, 247, 0, 419, 220, 0, 400,
  367, 0, 399, 342, 165, 0, 398, 317, 140, 0, 397, 292, 0, 396, 267, 90, 0, 395, 248, 65, 0, 394,
  221, 0, 393, 17, 0, 348, 315, 0, 322, 289, 0, 321, 264, 87, 0, 316, 139, 0, 296, 263, 64, 0,
  295, 238, 61, 0, 294, 225, 0, 291, 222, 0, 290, 113, 0, 270, 237, 0, 269, 212, 35, 0, 268, 199,
  0, 266, 137, 0, 265, 144, 40, 0, 244, 211, 0, 243, 200, 0, 242, 161, 0, 241, 136, 15, 0, 240,
  111, 0, 239, 86, 0, 218, 185, 0, 217, 174, 0, 216, 135, 14, 0, 215, 110, 0, 214, 85, 0, 213,
  60, 0, 190, 109, 0, 189, 84, 0, 188, 59, 0, 187, 34, 0, 186, 13, 0, 175, 112, 0, 164, 83,
  0, 163, 58, 0, 162, 33, 0, 150, 62, 45, 0, 149, 44, 0, 148, 108, 0, 138, 57, 0, 125, 20,
  0, 124, 19, 0, 123, 114, 0, 122, 82, 0, 100, 18, 0, 98, 10, 0, 97, 88, 32, 0, 96, 56,
  0, 73, 9, 0, 72, 8, 0, 71, 31, 0, 70, 30, 0, 47, 7, 0, 46, 6, 0]

theorem row25_2 :
    packedRimCheck ((0 : Fin 25),2) (remainingGap []) (degreeGapRows 25 (by decide) gapWords25_2) = true ∧
    packedRimBound ((0 : Fin 25),2) (remainingGap []) (degreeGapRows 25 (by decide) gapWords25_2) < densityBound 25+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords25_3 : List Nat := [
  550, 373, 220, 0, 525, 372, 199, 0, 524, 347, 194, 0, 500, 371, 218, 0, 499, 346, 173, 0, 498, 325,
  0, 475, 370, 217, 0, 474, 345, 192, 0, 473, 320, 147, 0, 472, 299, 0, 450, 369, 216, 0, 449, 344,
  191, 0, 448, 319, 166, 0, 447, 294, 121, 0, 446, 273, 168, 0, 425, 368, 195, 0, 424, 343, 190, 0,
  423, 318, 165, 0, 422, 293, 140, 0, 421, 268, 95, 0, 420, 247, 142, 0, 400, 295, 214, 0, 399, 342,
  169, 0, 398, 317, 164, 0, 397, 292, 139, 0, 396, 275, 0, 395, 242, 67, 0, 394, 221, 116, 0, 374,
  269, 188, 0, 350, 264, 0, 348, 291, 138, 0, 324, 267, 162, 0, 322, 265, 112, 0, 321, 240, 111, 0,
  316, 143, 0, 298, 241, 136, 0, 296, 239, 86, 0, 290, 117, 0, 272, 215, 110, 0, 270, 213, 62, 0,
  266, 249, 137, 0, 246, 189, 84, 0, 244, 187, 60, 0, 243, 200, 114, 0, 238, 91, 0, 225, 163, 0,
  223, 161, 0, 212, 65, 0, 197, 135, 0, 186, 59, 0, 175, 113, 70, 0, 174, 134, 0, 171, 109, 66,
  0, 160, 39, 0, 150, 93, 36, 0, 149, 87, 20, 0, 148, 108, 0, 145, 88, 57, 0, 125, 85, 18,
  0, 124, 69, 12, 0, 123, 90, 33, 0, 122, 82, 15, 0, 119, 74, 0, 100, 43, 0, 99, 35, 0,
  98, 58, 41, 0, 97, 64, 0, 96, 56, 0, 83, 40, 0, 73, 9, 0, 72, 32, 0, 71, 38, 7,
  0, 48, 34, 17, 0, 47, 14, 0, 46, 6, 0, 45, 31, 0, 19, 10, 0]

theorem row25_3 :
    packedRimCheck ((0 : Fin 25),3) (remainingGap [2]) (degreeGapRows 25 (by decide) gapWords25_3) = true ∧
    packedRimBound ((0 : Fin 25),3) (remainingGap [2]) (degreeGapRows 25 (by decide) gapWords25_3) < densityBound 25+1 := by
  decide +kernel

def gapWords25_4 : List Nat := [
  525, 372, 173, 140, 0, 500, 371, 194, 0, 499, 346, 147, 114, 0, 475, 370, 171, 0, 474, 345, 168, 90,
  0, 473, 320, 121, 0, 450, 369, 192, 39, 0, 449, 344, 145, 64, 0, 448, 319, 142, 0, 447, 300, 119,
  0, 425, 296, 191, 0, 424, 343, 166, 0, 423, 318, 0, 422, 293, 116, 0, 421, 274, 91, 0, 400, 295,
  190, 61, 0, 399, 294, 165, 87, 44, 0, 398, 317, 118, 0, 397, 292, 0, 396, 275, 139, 0, 395, 248,
  0, 374, 269, 164, 43, 0, 373, 268, 0, 350, 265, 0, 348, 291, 138, 92, 0, 347, 266, 113, 0, 324,
  267, 162, 67, 0, 322, 241, 112, 0, 321, 240, 41, 0, 298, 217, 136, 18, 0, 272, 239, 40, 0, 270,
  213, 60, 0, 249, 216, 17, 0, 246, 189, 84, 0, 244, 187, 85, 0, 243, 200, 0, 242, 225, 161, 65,
  0, 223, 214, 88, 0, 222, 137, 57, 0, 220, 163, 59, 0, 218, 175, 97, 0, 215, 110, 0, 199, 135,
  0, 197, 188, 34, 0, 196, 111, 19, 0, 174, 96, 0, 170, 109, 66, 0, 150, 70, 0, 149, 95, 13,
  0, 148, 36, 0, 144, 98, 0, 125, 20, 0, 124, 12, 0, 123, 83, 15, 0, 122, 58, 0, 100, 35,
  0, 74, 10, 0, 73, 33, 0, 72, 32, 0, 71, 31, 0, 48, 8, 0, 47, 7, 0, 46, 6, 0]

theorem row25_4 :
    packedRimCheck ((0 : Fin 25),4) (remainingGap [3, 2]) (degreeGapRows 25 (by decide) gapWords25_4) = true ∧
    packedRimBound ((0 : Fin 25),4) (remainingGap [3, 2]) (degreeGapRows 25 (by decide) gapWords25_4) < densityBound 25+1 := by
  decide +kernel

def gapWords25_5 : List Nat := [
  500, 371, 242, 0, 475, 370, 241, 0, 474, 345, 216, 0, 450, 321, 240, 0, 449, 344, 215, 0, 448, 319,
  190, 0, 425, 320, 191, 0, 424, 295, 214, 0, 423, 318, 189, 0, 422, 293, 164, 0, 400, 292, 223, 0,
  399, 294, 165, 0, 398, 269, 188, 0, 397, 268, 163, 0, 396, 275, 0, 374, 266, 197, 0, 373, 244, 139,
  0, 372, 267, 162, 0, 348, 243, 138, 0, 347, 218, 117, 0, 346, 225, 0, 325, 217, 148, 0, 322, 175,
  166, 0, 300, 195, 92, 0, 299, 170, 91, 0, 296, 149, 140, 0, 274, 169, 116, 0, 273, 192, 0, 270,
  123, 0, 249, 144, 0, 248, 143, 114, 0, 247, 122, 113, 0, 222, 121, 112, 0, 221, 137, 44, 0, 200,
  136, 119, 0, 199, 96, 0, 196, 110, 93, 0, 174, 95, 86, 0, 173, 85, 0, 171, 124, 0, 150, 69,
  14, 0, 147, 90, 35, 0, 145, 88, 33, 0, 125, 61, 18, 0, 99, 66, 0, 98, 65, 10, 0, 97,
  64, 9, 0, 84, 72, 0, 73, 40, 0, 71, 62, 7, 0, 67, 58, 0, 60, 43, 0, 59, 47, 38,
  0, 45, 36, 0, 41, 32, 0, 34, 17, 0, 21, 12, 0]

theorem row25_5 :
    packedRimCheck ((0 : Fin 25),5) (remainingGap [4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_5) = true ∧
    packedRimBound ((0 : Fin 25),5) (remainingGap [4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_5) < densityBound 25+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords25_6 : List Nat := [
  475, 346, 147, 114, 0, 450, 345, 192, 140, 45, 0, 449, 320, 121, 0, 425, 296, 191, 139, 96, 0, 424,
  319, 166, 0, 423, 294, 0, 400, 295, 190, 138, 69, 0, 399, 270, 165, 0, 398, 293, 93, 0, 397, 268,
  118, 0, 374, 269, 164, 70, 0, 373, 244, 144, 0, 372, 267, 117, 0, 371, 242, 142, 0, 350, 243, 0,
  348, 241, 0, 347, 218, 116, 0, 325, 220, 92, 0, 324, 217, 44, 0, 322, 215, 87, 0, 321, 216, 17,
  0, 300, 195, 123, 59, 0, 299, 194, 122, 0, 298, 169, 0, 275, 170, 90, 0, 274, 145, 0, 273, 168,
  62, 0, 272, 189, 85, 0, 249, 149, 34, 0, 248, 148, 0, 247, 111, 0, 246, 163, 0, 225, 137, 19,
  0, 223, 86, 43, 0, 222, 124, 0, 221, 67, 13, 0, 200, 113, 18, 0, 199, 60, 0, 197, 61, 15,
  0, 196, 91, 0, 175, 46, 0, 174, 38, 0, 173, 41, 0, 171, 66, 0, 150, 35, 0, 98, 65, 0,
  97, 33, 0, 72, 39, 0, 36, 14, 0]

theorem row25_6 :
    packedRimCheck ((0 : Fin 25),6) (remainingGap [5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_6) = true ∧
    packedRimBound ((0 : Fin 25),6) (remainingGap [5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_6) < densityBound 25+1 := by
  decide +kernel

def gapWords25_7 : List Nat := [
  450, 321, 174, 0, 425, 320, 199, 0, 424, 295, 166, 0, 399, 294, 165, 0, 398, 269, 140, 0, 373, 268,
  143, 0, 372, 243, 142, 0, 350, 221, 170, 0, 347, 242, 43, 0, 346, 225, 216, 0, 325, 220, 169, 0,
  324, 195, 116, 0, 300, 194, 171, 0, 299, 217, 122, 0, 298, 145, 88, 0, 275, 139, 0, 274, 149, 18,
  0, 273, 191, 148, 0, 272, 190, 147, 0, 249, 87, 70, 0, 248, 173, 164, 0, 247, 118, 39, 0, 246,
  123, 0, 223, 15, 0, 222, 119, 86, 0, 200, 121, 112, 0, 197, 92, 13, 0, 196, 117, 60, 0, 175,
  61, 44, 0, 138, 95, 0, 114, 97, 35, 0, 93, 66, 0, 91, 64, 0, 90, 67, 0, 71, 62, 0,
  69, 36, 0, 45, 12, 0, 19, 10, 0]

theorem row25_7 :
    packedRimCheck ((0 : Fin 25),7) (remainingGap [6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_7) = true ∧
    packedRimBound ((0 : Fin 25),7) (remainingGap [6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_7) < densityBound 25+1 := by
  decide +kernel

def gapWords25_8 : List Nat := [
  400, 247, 197, 171, 119, 93, 67, 41, 0, 374, 221, 195, 143, 117, 91, 65, 0, 350, 173, 0, 348, 147,
  0, 325, 244, 194, 168, 142, 116, 64, 38, 0, 324, 140, 92, 44, 0, 322, 191, 165, 139, 122, 113, 96,
  70, 0, 300, 61, 0, 299, 218, 192, 166, 88, 62, 0, 298, 148, 87, 0, 296, 95, 0, 275, 170, 0,
  274, 174, 0, 273, 144, 0, 272, 40, 0, 270, 118, 14, 0, 249, 199, 69, 43, 17, 0, 246, 196, 0,
  223, 39, 15, 0, 220, 36, 12, 0, 200, 35, 0]

theorem row25_8 :
    packedRimCheck ((0 : Fin 25),8) (remainingGap [7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_8) = true ∧
    packedRimBound ((0 : Fin 25),8) (remainingGap [7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_8) < densityBound 25+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords25_9 : List Nat := [
  400, 296, 0, 374, 270, 0, 350, 246, 221, 0, 348, 244, 195, 0, 325, 220, 117, 0, 324, 192, 0, 322,
  169, 66, 0, 300, 171, 114, 0, 298, 173, 0, 274, 199, 0, 273, 168, 65, 0, 272, 197, 0, 249, 144,
  41, 0, 248, 223, 15, 0, 247, 222, 14, 0, 225, 17, 0, 196, 147, 0, 166, 93, 0, 145, 88, 0,
  143, 118, 0, 142, 69, 0, 121, 64, 0, 119, 62, 0, 116, 39, 0, 95, 38, 0, 90, 13, 0]

theorem row25_9 :
    packedRimCheck ((0 : Fin 25),9) (remainingGap [8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_9) = true ∧
    packedRimBound ((0 : Fin 25),9) (remainingGap [8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_9) < densityBound 25+1 := by
  decide +kernel

def gapWords25_11 : List Nat := [
  350, 221, 0, 324, 195, 0, 300, 171, 0, 299, 194, 67, 0, 298, 223, 15, 0, 275, 170, 0, 274, 169,
  0, 273, 168, 41, 0, 272, 197, 0, 249, 144, 0, 248, 143, 0, 247, 142, 0, 246, 145, 0, 222, 38,
  0, 119, 14, 0, 118, 13, 0]

theorem row25_11 :
    packedRimCheck ((0 : Fin 25),11) (remainingGap [9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_11) = true ∧
    packedRimBound ((0 : Fin 25),11) (remainingGap [9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_11) < densityBound 25+1 := by
  decide +kernel

def gapWords25_12 : List Nat := [
  325, 196, 0, 300, 195, 0, 299, 170, 0, 274, 169, 0, 273, 144, 0, 248, 143, 0, 247, 39, 0, 222,
  117, 0]

theorem row25_12 :
    packedRimCheck ((0 : Fin 25),12) (remainingGap [11, 9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_12) = true ∧
    packedRimBound ((0 : Fin 25),12) (remainingGap [11, 9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 25 (by decide) gapWords25_12) < densityBound 25+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords26_2 : List Nat := [
  624, 415, 231, 0, 598, 414, 230, 0, 597, 390, 123, 0, 572, 413, 229, 0, 571, 387, 203, 0, 570, 363,
  204, 0, 546, 412, 228, 0, 545, 386, 202, 0, 544, 364, 122, 0, 543, 336, 177, 43, 0, 520, 411, 120,
  0, 519, 385, 201, 0, 518, 359, 175, 42, 0, 517, 337, 96, 0, 516, 309, 150, 0, 494, 410, 226, 0,
  493, 384, 93, 0, 492, 358, 174, 41, 0, 491, 338, 121, 0, 490, 310, 69, 0, 489, 282, 0, 468, 409,
  225, 0, 467, 383, 199, 0, 466, 357, 66, 0, 465, 331, 147, 0, 464, 311, 95, 0, 463, 283, 0, 462,
  255, 0, 442, 408, 0, 441, 382, 198, 0, 440, 356, 172, 0, 439, 330, 0, 438, 312, 0, 437, 284, 68,
  0, 436, 256, 0, 435, 18, 0, 388, 354, 0, 361, 327, 0, 360, 301, 117, 0, 355, 171, 0, 334, 300,
  0, 333, 274, 90, 0, 332, 248, 64, 0, 329, 257, 0, 328, 148, 0, 307, 273, 39, 0, 306, 247, 63,
  0, 305, 221, 0, 304, 195, 0, 303, 285, 169, 0, 302, 176, 0, 280, 246, 13, 0, 279, 234, 0, 278,
  194, 0, 277, 168, 0, 276, 258, 142, 16, 0, 275, 149, 15, 0, 253, 219, 36, 0, 252, 207, 0, 251,
  167, 0, 250, 141, 0, 249, 115, 0, 224, 140, 40, 0, 223, 114, 0, 222, 88, 0, 220, 94, 10, 0,
  208, 166, 67, 0, 197, 113, 0, 196, 87, 0, 193, 35, 0, 182, 116, 0, 181, 139, 14, 0, 180, 138,
  0, 170, 86, 0, 156, 89, 0, 155, 47, 0, 154, 145, 46, 0, 153, 144, 19, 0, 143, 59, 0, 130,
  21, 0, 129, 62, 0, 128, 61, 0, 127, 118, 34, 0, 126, 85, 0, 104, 20, 0, 102, 60, 0, 101,
  33, 0, 100, 91, 32, 0, 99, 58, 0, 76, 9, 0, 75, 8, 0, 74, 7, 0, 73, 31, 0, 72,
  30, 0, 48, 6, 0]

theorem row26_2 :
    packedRimCheck ((0 : Fin 26),2) (remainingGap []) (degreeGapRows 26 (by decide) gapWords26_2) = true ∧
    packedRimBound ((0 : Fin 26),2) (remainingGap []) (degreeGapRows 26 (by decide) gapWords26_2) < densityBound 26+1 := by
  decide +kernel

def gapWords26_4 : List Nat := [
  598, 414, 255, 0, 572, 413, 41, 0, 571, 387, 228, 70, 0, 546, 412, 253, 0, 545, 386, 95, 0, 544,
  364, 205, 0, 520, 411, 252, 93, 0, 519, 385, 226, 68, 0, 518, 359, 0, 517, 337, 178, 69, 0, 494,
  410, 251, 0, 493, 384, 225, 67, 0, 492, 358, 199, 0, 491, 332, 0, 490, 310, 201, 0, 468, 409, 229,
  0, 467, 383, 224, 0, 466, 357, 198, 0, 465, 331, 172, 0, 464, 305, 0, 463, 283, 174, 0, 442, 333,
  249, 90, 0, 441, 382, 202, 0, 440, 356, 197, 0, 439, 330, 171, 0, 438, 312, 145, 0, 437, 278, 94,
  0, 436, 256, 147, 0, 415, 306, 222, 0, 390, 301, 148, 0, 388, 329, 0, 363, 304, 124, 0, 361, 302,
  0, 360, 276, 142, 43, 0, 355, 175, 0, 336, 277, 19, 0, 334, 275, 66, 0, 328, 144, 0, 309, 250,
  0, 307, 248, 0, 303, 285, 18, 0, 286, 247, 0, 282, 223, 0, 280, 221, 63, 0, 279, 234, 195, 0,
  274, 121, 12, 0, 259, 220, 0, 258, 194, 0, 232, 193, 91, 0, 231, 167, 0, 208, 169, 16, 0, 207,
  168, 123, 0, 204, 170, 62, 0, 196, 151, 9, 0, 182, 143, 20, 0, 181, 139, 0, 180, 141, 96, 0,
  177, 118, 60, 0, 166, 40, 0, 156, 117, 46, 0, 155, 116, 45, 0, 154, 120, 61, 0, 153, 114, 0,
  150, 102, 0, 140, 42, 0, 130, 99, 0, 129, 87, 0, 128, 86, 0, 127, 85, 0, 126, 59, 0, 115,
  6, 0, 112, 13, 0, 104, 73, 0, 103, 36, 0, 101, 34, 0, 100, 58, 0, 88, 77, 0, 78, 37,
  0, 76, 35, 0, 75, 33, 0, 74, 32, 0, 50, 8, 0, 49, 15, 0]

theorem row26_4 :
    packedRimCheck ((0 : Fin 26),4) (remainingGap [2]) (degreeGapRows 26 (by decide) gapWords26_4) = true ∧
    packedRimBound ((0 : Fin 26),4) (remainingGap [2]) (degreeGapRows 26 (by decide) gapWords26_4) < densityBound 26+1 := by
  decide +kernel

def gapWords26_6 : List Nat := [
  598, 414, 280, 97, 0, 571, 387, 253, 0, 546, 412, 278, 95, 0, 544, 364, 177, 0, 520, 411, 277, 94,
  0, 519, 385, 251, 0, 517, 337, 0, 494, 360, 276, 93, 0, 493, 384, 250, 0, 492, 358, 224, 0, 490,
  310, 226, 0, 468, 409, 256, 172, 0, 467, 333, 249, 0, 466, 357, 223, 0, 465, 331, 197, 0, 463, 283,
  199, 46, 0, 442, 355, 175, 0, 441, 382, 229, 0, 440, 306, 222, 0, 439, 330, 196, 96, 0, 438, 312,
  170, 0, 436, 252, 0, 415, 328, 148, 0, 413, 304, 195, 0, 388, 301, 121, 0, 386, 202, 168, 0, 361,
  274, 90, 0, 359, 225, 0, 338, 279, 37, 0, 334, 247, 118, 0, 332, 198, 123, 0, 311, 169, 0, 307,
  220, 143, 0, 305, 171, 72, 0, 303, 285, 68, 0, 286, 147, 102, 0, 284, 150, 78, 0, 259, 155, 35,
  0, 258, 166, 0, 257, 153, 87, 0, 234, 145, 100, 0, 232, 130, 0, 231, 154, 142, 0, 230, 193, 43,
  0, 208, 144, 0, 207, 126, 0, 205, 151, 0, 204, 129, 120, 0, 203, 139, 0, 182, 115, 0, 181, 122,
  39, 0, 180, 88, 70, 0, 178, 69, 0, 176, 128, 0, 156, 127, 0, 117, 61, 0, 114, 101, 42, 0,
  112, 89, 0, 103, 64, 19, 0, 85, 67, 0, 76, 47, 0, 75, 63, 0, 73, 34, 0, 62, 14, 0,
  60, 15, 0, 58, 40, 0, 51, 22, 0, 48, 36, 0, 45, 33, 0, 31, 13, 0, 21, 12, 0, 18,
  9, 0]

theorem row26_6 :
    packedRimCheck ((0 : Fin 26),6) (remainingGap [4, 2]) (degreeGapRows 26 (by decide) gapWords26_6) = true ∧
    packedRimBound ((0 : Fin 26),6) (remainingGap [4, 2]) (degreeGapRows 26 (by decide) gapWords26_6) < densityBound 26+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords26_8 : List Nat := [
  598, 414, 305, 0, 571, 387, 278, 0, 546, 411, 312, 0, 544, 364, 0, 519, 384, 285, 0, 517, 337, 178,
  0, 494, 409, 310, 0, 492, 357, 258, 0, 490, 306, 123, 96, 69, 42, 15, 0, 468, 359, 0, 467, 382,
  283, 0, 465, 330, 231, 122, 0, 463, 279, 0, 441, 332, 124, 99, 74, 49, 24, 0, 440, 355, 256, 0,
  438, 303, 204, 0, 436, 252, 0, 413, 328, 229, 121, 0, 390, 255, 203, 166, 41, 0, 386, 301, 202, 94,
  0, 363, 228, 174, 147, 120, 66, 0, 360, 276, 91, 64, 0, 338, 171, 46, 0, 336, 251, 199, 172, 145,
  0, 333, 274, 0, 311, 177, 127, 0, 309, 249, 197, 170, 116, 0, 286, 182, 155, 128, 47, 37, 0, 284,
  225, 180, 153, 72, 45, 0, 282, 247, 195, 141, 0, 259, 224, 89, 62, 0, 257, 222, 114, 0, 234, 207,
  0, 232, 205, 97, 70, 16, 0, 230, 149, 95, 14, 0, 220, 175, 148, 67, 40, 13, 0, 208, 198, 144,
  117, 90, 63, 36, 0, 181, 154, 100, 73, 19, 0, 150, 78, 0, 130, 103, 39, 0]

theorem row26_8 :
    packedRimCheck ((0 : Fin 26),8) (remainingGap [6, 4, 2]) (degreeGapRows 26 (by decide) gapWords26_8) = true ∧
    packedRimBound ((0 : Fin 26),8) (remainingGap [6, 4, 2]) (degreeGapRows 26 (by decide) gapWords26_8) < densityBound 26+1 := by
  decide +kernel

def gapWords26_12 : List Nat := [
  598, 517, 436, 364, 355, 0, 571, 490, 409, 337, 328, 0, 544, 463, 382, 310, 0, 494, 413, 274, 0, 467,
  386, 249, 0, 442, 361, 0, 440, 359, 128, 0, 415, 334, 0, 390, 307, 148, 0, 388, 332, 153, 0, 363,
  278, 99, 0, 338, 234, 0, 336, 232, 0, 312, 303, 145, 0, 311, 251, 207, 0, 309, 276, 150, 0, 301,
  283, 141, 87, 0, 286, 253, 94, 0, 285, 226, 68, 0, 284, 224, 45, 0, 282, 195, 151, 0, 259, 199,
  20, 0, 258, 174, 16, 0, 257, 170, 126, 0, 256, 114, 76, 60, 0, 231, 89, 0, 229, 120, 0, 228,
  124, 0, 204, 95, 51, 0, 203, 168, 69, 0, 202, 143, 49, 0, 201, 182, 0, 178, 118, 74, 0, 177,
  93, 35, 0, 176, 67, 33, 0, 175, 116, 0, 149, 40, 0, 123, 78, 0, 121, 103, 0, 101, 62, 0,
  96, 37, 0, 91, 12, 0, 70, 6, 0, 66, 10, 0, 42, 24, 0, 41, 8, 0]

theorem row26_12 :
    packedRimCheck ((0 : Fin 26),12) (remainingGap [8, 6, 4, 2]) (degreeGapRows 26 (by decide) gapWords26_12) = true ∧
    packedRimBound ((0 : Fin 26),12) (remainingGap [8, 6, 4, 2]) (degreeGapRows 26 (by decide) gapWords26_12) < densityBound 26+1 := by
  decide +kernel

def gapWords27_2 : List Nat := [
  675, 458, 215, 128, 0, 648, 457, 240, 127, 0, 647, 432, 0, 621, 456, 239, 126, 0, 620, 429, 212, 99,
  0, 619, 404, 100, 0, 594, 455, 238, 125, 0, 593, 428, 211, 98, 0, 592, 405, 0, 591, 376, 72, 0,
  567, 454, 237, 0, 566, 427, 210, 97, 0, 565, 400, 183, 70, 0, 564, 377, 0, 563, 348, 0, 540, 453,
  236, 0, 539, 426, 209, 0, 538, 399, 182, 69, 0, 537, 378, 0, 536, 349, 71, 0, 535, 320, 0, 513,
  452, 0, 512, 425, 208, 0, 511, 398, 181, 42, 0, 510, 371, 154, 0, 509, 350, 0, 508, 321, 0, 507,
  292, 0, 486, 451, 234, 0, 485, 424, 0, 484, 397, 180, 0, 483, 370, 153, 0, 482, 351, 0, 481, 322,
  44, 0, 480, 293, 0, 479, 264, 0, 430, 395, 178, 0, 423, 206, 0, 402, 367, 150, 0, 401, 340, 0,
  396, 265, 0, 374, 339, 122, 0, 373, 312, 0, 372, 285, 68, 0, 369, 294, 0, 368, 177, 0, 346, 311,
  94, 0, 345, 284, 41, 0, 344, 257, 40, 0, 343, 324, 0, 342, 323, 0, 341, 266, 0, 318, 283, 66,
  0, 317, 256, 13, 0, 316, 229, 0, 315, 296, 0, 314, 295, 0, 313, 148, 0, 290, 255, 0, 289, 228,
  0, 288, 201, 0, 287, 268, 0, 286, 267, 0, 262, 243, 0, 261, 200, 0, 260, 173, 0, 259, 184, 0,
  258, 155, 43, 0, 233, 172, 0, 232, 145, 15, 0, 231, 156, 17, 0, 230, 91, 16, 0, 227, 152, 0,
  216, 147, 0, 205, 144, 14, 0, 204, 117, 0, 203, 90, 0, 202, 63, 0, 199, 124, 0, 189, 146, 0,
  188, 119, 0, 187, 143, 0, 176, 89, 0, 175, 62, 0, 174, 36, 0, 171, 96, 0, 162, 118, 0, 161,
  92, 0, 160, 116, 0, 159, 115, 0, 149, 88, 0, 135, 65, 0, 134, 64, 0, 133, 37, 0, 132, 45,
  10, 0, 131, 87, 0, 121, 60, 0, 120, 34, 0, 108, 48, 0, 107, 20, 0, 106, 35, 0, 105, 61,
  0, 104, 33, 0, 103, 59, 0, 93, 32, 0, 81, 19, 0, 79, 9, 0, 78, 8, 0, 77, 7, 0,
  76, 6, 0, 75, 31, 0, 49, 5, 0]

theorem row27_2 :
    packedRimCheck ((0 : Fin 27),2) (remainingGap []) (degreeGapRows 27 (by decide) gapWords27_2) = true ∧
    packedRimBound ((0 : Fin 27),2) (remainingGap []) (degreeGapRows 27 (by decide) gapWords27_2) < densityBound 27+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords27_3 : List Nat := [
  648, 457, 266, 0, 621, 456, 265, 0, 620, 429, 238, 0, 594, 455, 264, 0, 593, 428, 237, 0, 592, 405,
  0, 567, 454, 239, 0, 566, 427, 236, 0, 565, 400, 209, 0, 564, 377, 0, 540, 453, 262, 0, 539, 426,
  211, 0, 538, 399, 208, 0, 537, 378, 0, 536, 349, 0, 513, 452, 261, 0, 512, 425, 234, 0, 511, 398,
  183, 0, 510, 371, 180, 0, 509, 350, 0, 508, 321, 0, 486, 373, 260, 0, 485, 424, 233, 0, 484, 397,
  206, 0, 483, 370, 155, 0, 482, 351, 0, 481, 322, 0, 480, 293, 0, 458, 345, 232, 0, 432, 286, 267,
  0, 430, 369, 204, 0, 404, 343, 230, 0, 402, 341, 176, 0, 401, 340, 149, 0, 396, 205, 0, 376, 315,
  202, 0, 374, 313, 148, 0, 372, 297, 0, 368, 181, 0, 348, 287, 174, 0, 346, 285, 120, 0, 344, 269,
  0, 342, 323, 203, 0, 320, 259, 146, 0, 318, 257, 92, 0, 317, 256, 0, 316, 241, 0, 314, 295, 175,
  0, 312, 153, 0, 294, 200, 0, 292, 231, 118, 0, 290, 243, 0, 289, 228, 0, 288, 213, 0, 284, 125,
  0, 258, 127, 0, 229, 210, 10, 0, 216, 172, 0, 215, 173, 154, 0, 201, 182, 0, 189, 147, 0, 188,
  144, 0, 187, 178, 117, 0, 185, 150, 89, 0, 177, 116, 0, 162, 101, 66, 0, 161, 152, 91, 0, 160,
  99, 90, 0, 159, 124, 63, 0, 157, 122, 61, 0, 145, 126, 0, 135, 93, 20, 0, 134, 75, 0, 133,
  98, 37, 0, 132, 97, 88, 0, 131, 96, 35, 0, 129, 94, 33, 0, 121, 72, 0, 119, 70, 0, 108,
  73, 64, 0, 106, 71, 62, 0, 105, 44, 9, 0, 104, 69, 60, 0, 103, 68, 7, 0, 80, 47, 0,
  78, 45, 0, 77, 42, 0, 76, 43, 0, 52, 36, 17, 0, 51, 16, 0, 50, 41, 6, 0, 49, 40,
  5, 0, 38, 19, 0, 34, 15, 0, 23, 14, 0, 21, 12, 0]

theorem row27_3 :
    packedRimCheck ((0 : Fin 27),3) (remainingGap [2]) (degreeGapRows 27 (by decide) gapWords27_3) = true ∧
    packedRimBound ((0 : Fin 27),3) (remainingGap [2]) (degreeGapRows 27 (by decide) gapWords27_3) < densityBound 27+1 := by
  decide +kernel

def gapWords27_4 : List Nat := [
  621, 456, 213, 152, 0, 594, 455, 238, 0, 593, 428, 185, 124, 0, 567, 454, 237, 0, 566, 427, 210, 97,
  0, 565, 400, 157, 0, 540, 453, 236, 0, 539, 426, 209, 70, 0, 538, 399, 182, 0, 537, 378, 129, 0,
  513, 374, 131, 0, 512, 425, 208, 43, 0, 511, 398, 181, 0, 510, 371, 154, 0, 509, 350, 99, 0, 486,
  373, 234, 0, 485, 372, 68, 0, 484, 397, 180, 0, 483, 370, 153, 0, 482, 343, 126, 0, 481, 322, 0,
  458, 345, 206, 41, 0, 457, 344, 0, 432, 313, 148, 0, 430, 369, 178, 0, 429, 342, 125, 0, 405, 318,
  231, 0, 404, 317, 204, 0, 402, 341, 150, 0, 401, 314, 71, 0, 377, 316, 203, 0, 376, 315, 176, 98,
  0, 349, 288, 175, 45, 0, 348, 287, 122, 0, 346, 285, 94, 0, 324, 289, 202, 0, 321, 286, 147, 0,
  320, 259, 120, 0, 297, 262, 201, 0, 296, 261, 174, 96, 0, 294, 233, 146, 0, 293, 258, 119, 0, 292,
  257, 0, 290, 243, 0, 269, 260, 173, 69, 0, 268, 149, 35, 0, 266, 205, 118, 0, 265, 230, 91, 0,
  264, 229, 64, 0, 241, 232, 145, 0, 240, 121, 61, 0, 216, 106, 0, 215, 128, 93, 0, 212, 177, 90,
  0, 189, 105, 0, 188, 104, 0, 187, 117, 0, 184, 100, 0, 162, 76, 0, 161, 103, 0, 160, 73, 38,
  0, 159, 89, 0, 156, 80, 0, 135, 65, 0, 134, 47, 12, 0, 133, 72, 63, 0, 132, 62, 0, 108,
  48, 0, 107, 37, 0, 79, 44, 9, 0, 78, 34, 0, 77, 42, 33, 0, 52, 20, 0, 51, 36, 0,
  50, 15, 6, 0, 22, 13, 0, 19, 10, 0, 17, 8, 0, 16, 7, 0]

theorem row27_4 :
    packedRimCheck ((0 : Fin 27),4) (remainingGap [3, 2]) (degreeGapRows 27 (by decide) gapWords27_4) = true ∧
    packedRimBound ((0 : Fin 27),4) (remainingGap [3, 2]) (degreeGapRows 27 (by decide) gapWords27_4) < densityBound 27+1 := by
  decide +kernel

def gapWords27_5 : List Nat := [
  594, 455, 290, 0, 567, 454, 289, 0, 566, 427, 262, 0, 540, 401, 288, 0, 539, 426, 261, 0, 538, 399,
  234, 0, 513, 400, 287, 0, 512, 373, 260, 0, 511, 398, 233, 0, 510, 371, 206, 0, 486, 342, 295, 0,
  485, 372, 259, 0, 484, 345, 232, 0, 483, 370, 205, 0, 482, 351, 0, 458, 314, 267, 0, 457, 344, 231,
  0, 456, 343, 204, 0, 432, 293, 180, 0, 430, 317, 230, 0, 429, 316, 203, 0, 428, 315, 176, 0, 405,
  318, 153, 0, 404, 286, 239, 0, 402, 258, 211, 0, 377, 264, 177, 0, 376, 237, 150, 0, 374, 243, 0,
  349, 236, 175, 0, 348, 209, 148, 0, 346, 215, 0, 324, 202, 0, 323, 184, 149, 0, 321, 208, 147, 0,
  320, 189, 0, 297, 132, 97, 0, 296, 183, 174, 0, 292, 161, 0, 269, 156, 121, 0, 268, 181, 146, 0,
  265, 178, 91, 0, 241, 134, 0, 240, 133, 0, 216, 155, 120, 0, 213, 152, 65, 0, 212, 129, 0, 188,
  131, 0, 187, 126, 13, 0, 185, 124, 63, 0, 162, 127, 118, 0, 160, 125, 90, 0, 159, 100, 0, 157,
  122, 35, 0, 135, 104, 0, 107, 98, 37, 0, 106, 92, 45, 0, 105, 96, 9, 0, 103, 94, 7, 0,
  101, 78, 0, 99, 68, 0, 79, 70, 0, 77, 42, 0, 75, 66, 0, 73, 64, 0, 72, 49, 0, 71,
  62, 0, 69, 38, 0, 51, 20, 0, 48, 34, 0, 47, 16, 0, 44, 21, 0, 43, 12, 0, 40, 17,
  0, 23, 14, 0, 19, 10, 0]

theorem row27_5 :
    packedRimCheck ((0 : Fin 27),5) (remainingGap [4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_5) = true ∧
    packedRimBound ((0 : Fin 27),5) (remainingGap [4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_5) < densityBound 27+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords27_6 : List Nat := [
  567, 428, 211, 124, 0, 540, 427, 236, 97, 0, 539, 400, 183, 0, 513, 374, 157, 122, 0, 512, 399, 208,
  156, 0, 511, 372, 0, 486, 373, 234, 69, 0, 485, 346, 0, 484, 371, 180, 0, 483, 344, 153, 0, 458,
  345, 206, 154, 0, 457, 318, 127, 0, 456, 343, 152, 0, 455, 324, 176, 0, 432, 315, 128, 0, 430, 317,
  178, 0, 429, 316, 125, 0, 404, 287, 148, 0, 402, 289, 150, 0, 401, 288, 71, 0, 378, 261, 0, 376,
  259, 72, 0, 351, 290, 203, 99, 38, 0, 350, 233, 0, 348, 231, 93, 0, 323, 262, 175, 0, 322, 205,
  65, 0, 320, 189, 119, 0, 297, 232, 45, 0, 296, 134, 37, 0, 295, 260, 147, 0, 294, 177, 91, 0,
  292, 161, 92, 0, 269, 204, 36, 17, 0, 268, 160, 63, 0, 267, 159, 0, 266, 132, 0, 264, 133, 64,
  0, 243, 182, 121, 0, 241, 131, 0, 240, 101, 66, 0, 239, 126, 13, 0, 238, 106, 0, 216, 149, 0,
  215, 76, 41, 0, 213, 100, 0, 212, 73, 12, 0, 210, 98, 0, 188, 75, 40, 0, 187, 48, 0, 185,
  43, 0, 184, 70, 0, 162, 104, 0, 105, 96, 35, 0, 78, 20, 0, 50, 15, 0, 49, 19, 0, 44,
  14, 0]

theorem row27_6 :
    packedRimCheck ((0 : Fin 27),6) (remainingGap [5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_6) = true ∧
    packedRimBound ((0 : Fin 27),6) (remainingGap [5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_6) < densityBound 27+1 := by
  decide +kernel

def gapWords27_7 : List Nat := [
  540, 401, 210, 0, 513, 400, 241, 0, 512, 373, 0, 486, 344, 269, 0, 485, 372, 213, 0, 484, 345, 180,
  0, 458, 316, 0, 457, 318, 153, 0, 456, 317, 152, 0, 430, 288, 0, 429, 290, 125, 0, 428, 297, 0,
  405, 289, 0, 402, 260, 185, 0, 378, 265, 204, 0, 377, 261, 0, 374, 243, 0, 351, 238, 177, 0, 350,
  237, 176, 0, 349, 262, 149, 0, 346, 233, 94, 0, 324, 234, 159, 0, 323, 184, 97, 0, 322, 232, 157,
  0, 321, 205, 76, 0, 296, 209, 148, 0, 295, 160, 0, 294, 181, 120, 0, 293, 206, 93, 0, 268, 187,
  0, 267, 154, 41, 0, 266, 133, 0, 240, 161, 0, 239, 178, 65, 0, 216, 155, 68, 0, 215, 128, 15,
  0, 212, 183, 0, 211, 150, 37, 0, 189, 132, 0, 188, 131, 0, 129, 100, 0, 127, 98, 0, 126, 101,
  0, 124, 105, 0, 122, 103, 0, 99, 70, 0, 96, 77, 0, 92, 73, 0, 75, 66, 0, 72, 47, 0,
  71, 42, 0, 64, 45, 0, 49, 40, 0, 48, 36, 0, 44, 19, 0, 38, 13, 0, 21, 12, 0]

theorem row27_7 :
    packedRimCheck ((0 : Fin 27),7) (remainingGap [6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_7) = true ∧
    packedRimBound ((0 : Fin 27),7) (remainingGap [6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_7) < densityBound 27+1 := by
  decide +kernel

def gapWords27_8 : List Nat := [
  513, 374, 0, 486, 373, 234, 208, 182, 156, 0, 485, 346, 181, 155, 129, 103, 0, 458, 345, 206, 180, 154,
  128, 0, 457, 318, 153, 127, 101, 75, 0, 432, 317, 99, 71, 43, 0, 430, 289, 150, 0, 429, 290, 125,
  73, 47, 0, 405, 292, 205, 0, 404, 265, 178, 152, 126, 100, 48, 0, 402, 261, 0, 401, 262, 97, 45,
  19, 0, 378, 239, 213, 187, 0, 377, 264, 177, 0, 376, 237, 211, 185, 159, 124, 98, 72, 20, 0, 351,
  238, 212, 160, 0, 350, 93, 0, 349, 236, 210, 184, 149, 0, 348, 233, 121, 0, 324, 65, 0, 323, 132,
  0, 322, 104, 76, 0, 321, 69, 17, 0, 320, 94, 68, 42, 16, 0, 297, 66, 38, 0, 296, 188, 0,
  293, 41, 15, 0, 269, 215, 0, 266, 40, 14, 0, 216, 37, 0]

theorem row27_8 :
    packedRimCheck ((0 : Fin 27),8) (remainingGap [7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_8) = true ∧
    packedRimBound ((0 : Fin 27),8) (remainingGap [7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_8) < densityBound 27+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords27_9 : List Nat := [
  432, 293, 206, 0, 405, 292, 153, 0, 404, 265, 178, 0, 378, 264, 0, 377, 238, 125, 0, 376, 237, 150,
  0, 351, 212, 99, 0, 350, 234, 159, 0, 348, 209, 122, 0, 324, 211, 124, 0, 322, 187, 0, 321, 208,
  69, 0, 320, 185, 0, 296, 215, 0, 295, 182, 43, 0, 294, 213, 0, 269, 156, 17, 0, 268, 241, 0,
  267, 240, 0, 266, 239, 0, 183, 128, 0, 181, 154, 0, 180, 127, 0, 157, 96, 0, 155, 100, 0, 152,
  73, 0, 131, 70, 0, 129, 94, 0, 126, 47, 0, 103, 68, 0, 101, 66, 0, 98, 15, 0, 75, 40,
  0, 41, 14, 0]

theorem row27_9 :
    packedRimCheck ((0 : Fin 27),9) (remainingGap [8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_9) = true ∧
    packedRimBound ((0 : Fin 27),9) (remainingGap [8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_9) < densityBound 27+1 := by
  decide +kernel

def gapWords27_11 : List Nat := [
  432, 320, 0, 405, 292, 153, 0, 404, 265, 152, 0, 378, 239, 126, 0, 376, 237, 124, 0, 350, 211, 98,
  0, 349, 236, 97, 0, 348, 213, 0, 324, 185, 72, 0, 323, 210, 71, 0, 322, 241, 0, 321, 240, 0,
  297, 184, 45, 0, 296, 209, 96, 0, 295, 208, 69, 0, 294, 181, 68, 0, 293, 180, 41, 0, 269, 182,
  43, 0, 268, 155, 42, 0, 267, 154, 15, 0, 266, 157, 0, 183, 70, 0, 156, 17, 0, 129, 16, 0,
  127, 40, 0, 101, 14, 0, 100, 13, 0]

theorem row27_11 :
    packedRimCheck ((0 : Fin 27),11) (remainingGap [9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_11) = true ∧
    packedRimBound ((0 : Fin 27),11) (remainingGap [9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_11) < densityBound 27+1 := by
  decide +kernel

def gapWords27_12 : List Nat := [
  405, 266, 153, 0, 377, 238, 125, 0, 351, 212, 99, 0, 350, 237, 98, 0, 349, 210, 97, 0, 324, 211,
  72, 0, 323, 184, 71, 0, 322, 209, 70, 0, 321, 182, 69, 0, 296, 183, 44, 0, 295, 156, 43, 0,
  294, 181, 42, 0, 293, 154, 41, 0, 268, 155, 16, 0, 267, 128, 15, 0, 240, 127, 14, 0]

theorem row27_12 :
    packedRimCheck ((0 : Fin 27),12) (remainingGap [11, 9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_12) = true ∧
    packedRimBound ((0 : Fin 27),12) (remainingGap [11, 9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_12) < densityBound 27+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords27_13 : List Nat := [
  378, 239, 126, 0, 351, 238, 99, 0, 350, 211, 98, 0, 323, 210, 71, 0, 322, 183, 70, 0, 295, 182,
  43, 0, 294, 155, 42, 0, 267, 154, 15, 0]

theorem row27_13 :
    packedRimCheck ((0 : Fin 27),13) (remainingGap [12, 11, 9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_13) = true ∧
    packedRimBound ((0 : Fin 27),13) (remainingGap [12, 11, 9, 8, 7, 6, 5, 4, 3, 2]) (degreeGapRows 27 (by decide) gapWords27_13) < densityBound 27+1 := by
  decide +kernel

def gapWords28_4 : List Nat := [
  728, 503, 305, 0, 700, 502, 304, 0, 699, 476, 278, 0, 672, 501, 303, 0, 671, 473, 275, 104, 0, 670,
  447, 276, 50, 0, 644, 500, 302, 0, 643, 472, 274, 103, 0, 642, 448, 162, 0, 641, 418, 247, 0, 616,
  499, 159, 0, 615, 471, 273, 102, 0, 614, 443, 245, 0, 613, 419, 133, 0, 612, 389, 218, 0, 588, 498,
  300, 129, 0, 587, 470, 130, 0, 586, 442, 244, 0, 585, 420, 158, 0, 584, 390, 0, 583, 360, 189, 0,
  560, 497, 299, 0, 559, 469, 271, 45, 0, 558, 441, 0, 557, 413, 215, 0, 556, 391, 75, 0, 555, 361,
  0, 554, 331, 160, 0, 532, 496, 0, 531, 468, 270, 0, 530, 440, 242, 0, 529, 412, 0, 528, 392, 157,
  0, 527, 362, 0, 526, 332, 0, 525, 131, 0, 474, 438, 0, 445, 409, 186, 0, 444, 381, 183, 0, 439,
  241, 0, 416, 380, 0, 415, 352, 154, 0, 414, 336, 155, 0, 411, 333, 0, 410, 216, 0, 387, 351, 128,
  0, 386, 323, 125, 0, 385, 307, 126, 0, 384, 267, 0, 383, 363, 239, 0, 382, 246, 0, 358, 322, 97,
  0, 357, 308, 0, 356, 266, 0, 355, 238, 0, 354, 334, 210, 0, 353, 217, 0, 329, 293, 0, 328, 279,
  0, 327, 249, 0, 326, 209, 0, 325, 181, 100, 0, 324, 188, 101, 0, 298, 220, 0, 297, 180, 99, 0,
  296, 152, 73, 0, 295, 124, 17, 0, 294, 187, 71, 0, 269, 191, 74, 0, 268, 151, 0, 265, 70, 0,
  264, 96, 0, 252, 206, 0, 250, 207, 42, 0, 240, 150, 0, 237, 72, 39, 0, 236, 66, 43, 0, 235,
  94, 0, 224, 178, 16, 0, 223, 177, 15, 0, 221, 212, 0, 213, 123, 0, 211, 121, 0, 208, 65, 0,
  196, 153, 0, 195, 149, 0, 194, 148, 0, 192, 122, 18, 0, 184, 76, 67, 0, 182, 92, 0, 179, 44,
  8, 0, 168, 108, 0, 167, 107, 0, 166, 120, 0, 165, 119, 0, 163, 111, 0, 140, 49, 13, 0, 139,
  93, 0, 138, 47, 38, 0, 137, 91, 0, 136, 90, 0, 134, 84, 0, 112, 79, 0, 110, 64, 0, 109,
  63, 0, 83, 37, 0, 82, 46, 0, 81, 36, 0, 80, 35, 0, 62, 12, 0, 56, 23, 0, 55, 22,
  0, 54, 21, 0, 53, 20, 0, 52, 6, 0]

theorem row28_4 :
    packedRimCheck ((0 : Fin 28),4) (remainingGap []) (degreeGapRows 28 (by decide) gapWords28_4) = true ∧
    packedRimBound ((0 : Fin 28),4) (remainingGap []) (degreeGapRows 28 (by decide) gapWords28_4) < densityBound 28+1 := by
  decide +kernel

def gapWords28_6 : List Nat := [
  728, 503, 332, 79, 0, 700, 502, 331, 133, 0, 699, 476, 192, 0, 671, 473, 302, 0, 670, 447, 303, 0,
  644, 500, 329, 131, 0, 642, 448, 277, 78, 0, 641, 418, 274, 0, 616, 499, 328, 130, 0, 615, 471, 300,
  0, 613, 419, 248, 0, 612, 389, 245, 0, 588, 444, 327, 129, 0, 587, 470, 299, 0, 586, 442, 271, 0,
  584, 390, 273, 0, 583, 360, 216, 162, 0, 560, 497, 186, 0, 559, 415, 298, 0, 558, 441, 270, 0, 557,
  413, 242, 0, 555, 361, 244, 0, 554, 189, 18, 0, 532, 496, 0, 531, 468, 0, 530, 386, 269, 0, 529,
  412, 241, 0, 528, 392, 184, 0, 526, 215, 21, 0, 525, 187, 0, 501, 384, 240, 0, 474, 438, 0, 472,
  355, 211, 75, 0, 445, 409, 0, 443, 336, 182, 0, 416, 380, 157, 0, 414, 307, 0, 410, 212, 158, 0,
  387, 351, 126, 0, 385, 278, 0, 383, 363, 47, 0, 381, 183, 0, 364, 323, 72, 0, 358, 322, 0, 357,
  308, 267, 0, 356, 249, 0, 354, 334, 45, 0, 352, 154, 0, 335, 326, 128, 0, 325, 305, 0, 306, 297,
  71, 0, 296, 276, 152, 0, 294, 100, 0, 293, 125, 0, 279, 238, 155, 0, 268, 219, 132, 0, 265, 153,
  0, 264, 123, 44, 0, 252, 206, 17, 0, 250, 209, 160, 0, 247, 148, 12, 0, 239, 190, 14, 0, 236,
  122, 0, 235, 99, 10, 0, 224, 178, 0, 223, 177, 0, 221, 180, 0, 220, 166, 120, 0, 218, 140, 0,
  213, 159, 96, 0, 210, 103, 94, 0, 207, 149, 42, 0, 196, 165, 0, 195, 105, 0, 194, 163, 0, 191,
  139, 0, 181, 102, 0, 168, 137, 0, 167, 136, 0, 138, 95, 0, 119, 52, 0, 111, 68, 0, 110, 101,
  38, 0, 109, 84, 0, 108, 65, 0, 104, 73, 0, 93, 41, 0, 91, 51, 0, 82, 46, 0, 81, 67,
  0, 76, 56, 0, 74, 49, 0, 64, 39, 0, 62, 13, 0, 55, 24, 0, 50, 36, 0, 35, 15, 0]

theorem row28_6 :
    packedRimCheck ((0 : Fin 28),6) (remainingGap [4]) (degreeGapRows 28 (by decide) gapWords28_6) = true ∧
    packedRimBound ((0 : Fin 28),6) (remainingGap [4]) (degreeGapRows 28 (by decide) gapWords28_6) < densityBound 28+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords28_8 : List Nat := [
  728, 503, 0, 700, 502, 358, 0, 699, 474, 0, 671, 473, 329, 0, 670, 445, 0, 644, 443, 269, 220, 0,
  642, 448, 0, 641, 416, 0, 615, 444, 327, 0, 613, 419, 0, 612, 387, 216, 189, 162, 0, 588, 441, 363,
  0, 586, 415, 298, 0, 584, 390, 300, 0, 583, 274, 218, 0, 560, 497, 332, 0, 559, 412, 334, 0, 557,
  392, 356, 0, 555, 361, 271, 0, 554, 245, 47, 0, 532, 496, 0, 531, 468, 303, 0, 530, 386, 296, 0,
  528, 357, 240, 213, 186, 159, 0, 526, 328, 0, 525, 20, 0, 501, 354, 276, 0, 499, 305, 215, 0, 472,
  336, 0, 470, 299, 0, 467, 242, 0, 439, 241, 187, 0, 438, 46, 17, 0, 420, 381, 158, 0, 414, 307,
  0, 410, 212, 0, 409, 184, 157, 0, 391, 352, 129, 0, 385, 278, 0, 383, 247, 160, 131, 0, 380, 155,
  128, 0, 364, 325, 102, 0, 362, 323, 100, 0, 351, 73, 0, 335, 191, 137, 0, 333, 294, 182, 124, 0,
  322, 154, 125, 0, 308, 235, 206, 0, 306, 270, 0, 304, 265, 209, 151, 0, 293, 70, 41, 0, 279, 223,
  211, 196, 0, 277, 238, 122, 15, 0, 275, 236, 178, 13, 0, 267, 130, 103, 76, 49, 22, 0, 264, 39,
  12, 0, 252, 194, 165, 107, 78, 0, 250, 221, 192, 134, 105, 56, 27, 0, 249, 195, 149, 0, 248, 219,
  161, 132, 74, 16, 0, 246, 188, 101, 43, 14, 0, 224, 183, 96, 67, 38, 0, 177, 108, 0, 167, 140,
  104, 50, 0, 166, 120, 0, 138, 111, 84, 75, 21, 0, 133, 97, 0, 95, 80, 68, 53, 0, 93, 51,
  0, 91, 71, 42, 0, 79, 33, 0, 64, 44, 0]

theorem row28_8 :
    packedRimCheck ((0 : Fin 28),8) (remainingGap [6, 4]) (degreeGapRows 28 (by decide) gapWords28_8) = true ∧
    packedRimBound ((0 : Fin 28),8) (remainingGap [6, 4]) (degreeGapRows 28 (by decide) gapWords28_8) < densityBound 28+1 := by
  decide +kernel

def gapWords28_12 : List Nat := [
  728, 503, 0, 700, 557, 441, 0, 699, 476, 0, 671, 528, 412, 0, 670, 447, 249, 0, 644, 555, 419, 0,
  642, 499, 383, 0, 641, 418, 274, 0, 615, 526, 390, 0, 613, 470, 354, 0, 612, 389, 134, 0, 586, 497,
  361, 0, 584, 448, 331, 0, 583, 360, 0, 554, 47, 0, 532, 496, 0, 525, 300, 0, 474, 439, 303, 51,
  0, 468, 332, 17, 0, 467, 273, 102, 0, 445, 410, 78, 0, 438, 244, 0, 420, 358, 138, 0, 416, 381,
  245, 0, 409, 215, 0, 392, 209, 151, 0, 391, 327, 220, 0, 387, 352, 216, 0, 380, 186, 0, 364, 252,
  0, 363, 246, 0, 362, 250, 0, 351, 158, 0, 336, 219, 182, 0, 335, 298, 191, 0, 334, 325, 126, 0,
  333, 296, 189, 0, 323, 304, 187, 0, 322, 276, 0, 308, 271, 235, 0, 307, 217, 18, 0, 306, 269, 162,
  0, 305, 242, 93, 35, 0, 294, 180, 0, 293, 247, 0, 279, 213, 177, 0, 278, 188, 0, 277, 240, 133,
  0, 267, 218, 155, 0, 264, 206, 148, 128, 0, 223, 160, 111, 0, 196, 159, 42, 0, 192, 129, 90, 0,
  190, 153, 46, 0, 165, 122, 0, 163, 124, 0, 161, 71, 0, 136, 100, 0, 132, 20, 0, 131, 95, 53,
  0, 119, 99, 0, 109, 101, 0, 107, 70, 61, 0, 105, 97, 0, 104, 84, 0, 82, 74, 0, 80, 72,
  0, 75, 66, 0, 73, 64, 0, 68, 37, 0, 56, 10, 0, 45, 6, 0, 44, 24, 0, 43, 8, 0,
  41, 32, 0, 39, 3, 0]

theorem row28_12 :
    packedRimCheck ((0 : Fin 28),12) (remainingGap [8, 6, 4]) (degreeGapRows 28 (by decide) gapWords28_12) = true ∧
    packedRimBound ((0 : Fin 28),12) (remainingGap [8, 6, 4]) (degreeGapRows 28 (by decide) gapWords28_12) < densityBound 28+1 := by
  decide +kernel

def gapWords28_14 : List Nat := [
  728, 503, 0, 700, 613, 526, 439, 0, 699, 476, 0, 671, 584, 497, 410, 0, 670, 447, 276, 0, 642, 555,
  468, 26, 0, 641, 418, 163, 0, 612, 389, 134, 0, 588, 501, 352, 0, 583, 360, 76, 0, 559, 472, 325,
  0, 554, 329, 0, 532, 496, 302, 0, 530, 443, 138, 0, 525, 300, 0, 474, 438, 0, 467, 273, 0, 445,
  409, 0, 420, 252, 0, 416, 380, 0, 414, 246, 0, 392, 383, 157, 0, 391, 356, 107, 0, 387, 381, 0,
  364, 271, 22, 0, 363, 354, 128, 0, 362, 327, 0, 351, 244, 0, 335, 242, 167, 0, 334, 298, 72, 0,
  333, 269, 44, 0, 323, 275, 0, 322, 215, 0, 308, 235, 99, 0, 306, 236, 0, 305, 296, 140, 0, 294,
  248, 0, 293, 70, 0, 279, 207, 0, 265, 221, 0, 264, 41, 0, 247, 211, 82, 0, 219, 184, 0, 218,
  182, 0, 217, 73, 37, 0, 206, 12, 0, 194, 188, 0, 192, 153, 0, 190, 155, 0, 189, 126, 53, 0,
  178, 91, 4, 0, 165, 130, 0, 161, 62, 0, 160, 124, 0, 149, 33, 0, 136, 101, 0, 131, 111, 0,
  109, 103, 0, 102, 66, 0, 97, 80, 0, 95, 55, 0, 84, 49, 0, 74, 8, 0, 68, 32, 0, 56,
  47, 0, 43, 10, 0, 39, 3, 0, 27, 18, 0]

theorem row28_14 :
    packedRimCheck ((0 : Fin 28),14) (remainingGap [12, 8, 6, 4]) (degreeGapRows 28 (by decide) gapWords28_14) = true ∧
    packedRimBound ((0 : Fin 28),14) (remainingGap [12, 8, 6, 4]) (degreeGapRows 28 (by decide) gapWords28_14) < densityBound 28+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords28_2 : List Nat := [
  728, 503, 0, 700, 277, 0, 699, 476, 0, 671, 248, 0, 670, 447, 0, 644, 275, 0, 642, 219, 0, 641,
  418, 47, 0, 615, 246, 0, 613, 190, 0, 612, 389, 0, 588, 273, 0, 586, 217, 0, 584, 161, 0, 583,
  360, 0, 559, 244, 0, 557, 188, 51, 0, 555, 132, 0, 554, 331, 0, 532, 496, 271, 0, 530, 215, 0,
  528, 159, 0, 526, 103, 0, 525, 302, 0, 501, 186, 43, 0, 499, 130, 0, 497, 74, 0, 474, 438, 213,
  0, 472, 157, 0, 470, 101, 0, 467, 242, 0, 445, 409, 184, 0, 443, 128, 0, 441, 72, 0, 420, 267,
  0, 416, 380, 155, 0, 414, 99, 0, 391, 238, 0, 387, 351, 126, 0, 385, 70, 0, 364, 265, 0, 362,
  209, 0, 358, 322, 97, 0, 335, 236, 0, 333, 180, 37, 0, 329, 293, 68, 0, 306, 207, 0, 304, 151,
  0, 300, 264, 0, 298, 18, 0, 296, 16, 0, 294, 14, 0, 269, 45, 0, 252, 206, 0, 235, 41, 0,
  223, 178, 0, 196, 124, 0, 194, 149, 0, 182, 10, 0, 167, 122, 0, 165, 120, 0, 153, 8, 0, 140,
  95, 0, 138, 93, 0, 136, 91, 0, 111, 66, 0, 109, 64, 0, 107, 62, 0, 84, 20, 0, 78, 32,
  0, 53, 35, 0]

theorem row28_2 :
    packedRimCheck ((0 : Fin 28),2) (remainingGap [14, 12, 8, 6, 4]) (degreeGapRows 28 (by decide) gapWords28_2) = true ∧
    packedRimBound ((0 : Fin 28),2) (remainingGap [14, 12, 8, 6, 4]) (degreeGapRows 28 (by decide) gapWords28_2) < densityBound 28+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords31_8 : List Nat := [
  899, 650, 0, 868, 649, 0, 867, 620, 0, 837, 648, 0, 836, 617, 0, 835, 588, 0, 806, 647, 0, 805,
  616, 0, 804, 589, 0, 803, 556, 0, 775, 646, 0, 774, 615, 0, 773, 584, 0, 772, 557, 0, 771, 524,
  0, 744, 645, 0, 743, 614, 0, 742, 583, 0, 741, 558, 0, 740, 525, 0, 739, 492, 0, 713, 644, 0,
  712, 613, 0, 711, 582, 0, 710, 551, 0, 709, 526, 0, 708, 493, 0, 707, 460, 0, 682, 643, 0, 681,
  612, 0, 680, 581, 0, 679, 550, 0, 678, 519, 0, 677, 494, 0, 676, 461, 0, 675, 428, 0, 618, 579,
  0, 611, 396, 0, 586, 547, 0, 585, 516, 0, 580, 429, 0, 554, 515, 0, 553, 484, 0, 552, 465, 0,
  549, 462, 0, 548, 397, 0, 522, 483, 0, 521, 452, 0, 520, 433, 0, 518, 359, 0, 517, 430, 0, 496,
  487, 0, 490, 451, 0, 489, 434, 0, 488, 401, 0, 486, 327, 0, 485, 398, 0, 464, 455, 0, 458, 419,
  0, 457, 402, 0, 456, 369, 0, 454, 295, 0, 453, 366, 0, 432, 423, 0, 426, 403, 0, 425, 370, 0,
  424, 337, 0, 422, 263, 233, 173, 143, 0, 421, 334, 0, 420, 365, 0, 400, 391, 0, 394, 371, 0, 393,
  338, 0, 392, 305, 0, 390, 239, 207, 175, 111, 0, 389, 302, 0, 388, 333, 0, 387, 364, 0, 372, 297,
  50, 0, 368, 329, 0, 362, 339, 0, 361, 306, 0, 360, 273, 209, 177, 145, 113, 81, 0, 358, 199, 169,
  109, 79, 0, 357, 270, 238, 206, 174, 142, 110, 0, 356, 301, 0, 355, 332, 0, 341, 296, 234, 202, 170,
  106, 74, 42, 0, 340, 265, 201, 137, 105, 73, 0, 336, 291, 229, 197, 0, 330, 307, 0, 328, 204, 172,
  140, 76, 44, 12, 0, 326, 167, 112, 0, 325, 141, 51, 21, 0, 324, 269, 237, 205, 77, 45, 0, 323,
  300, 0, 309, 264, 232, 200, 136, 104, 72, 17, 0, 308, 231, 216, 186, 0, 304, 259, 227, 0, 298, 275,
  243, 179, 147, 115, 83, 19, 0, 294, 135, 15, 0, 293, 46, 14, 0, 292, 230, 166, 0, 279, 247, 215,
  183, 119, 87, 55, 23, 0, 277, 268, 245, 213, 149, 117, 85, 53, 0, 276, 244, 212, 180, 148, 116, 93,
  84, 29, 0, 274, 242, 210, 178, 155, 146, 123, 59, 27, 0, 272, 240, 217, 208, 185, 153, 89, 57, 25,
  0, 266, 236, 176, 56, 47, 0, 262, 134, 0, 261, 165, 0, 260, 196, 13, 0, 248, 184, 152, 120, 88,
  41, 0, 195, 90, 60, 0, 154, 124, 0, 144, 114, 24, 0, 133, 58, 0, 122, 92, 62, 10, 0, 103,
  80, 16, 0, 82, 52, 0, 49, 40, 0]

theorem row31_8 :
    packedRimCheck ((0 : Fin 31),8) (remainingGap []) (degreeGapRows 31 (by decide) gapWords31_8) = true ∧
    packedRimBound ((0 : Fin 31),8) (remainingGap []) (degreeGapRows 31 (by decide) gapWords31_8) < densityBound 31+1 := by
  decide +kernel

def gapWords31_9 : List Nat := [
  899, 650, 461, 0, 868, 589, 460, 0, 867, 620, 0, 837, 648, 433, 0, 836, 557, 428, 0, 835, 588, 429,
  0, 806, 647, 458, 0, 805, 616, 401, 0, 804, 525, 396, 0, 803, 556, 397, 0, 775, 646, 431, 0, 774,
  615, 426, 0, 773, 584, 369, 0, 772, 493, 364, 0, 771, 524, 365, 0, 744, 645, 456, 0, 743, 614, 399,
  0, 742, 583, 394, 0, 741, 552, 337, 0, 740, 336, 0, 739, 492, 333, 0, 712, 613, 424, 0, 711, 582,
  367, 0, 710, 551, 362, 0, 709, 520, 305, 0, 708, 332, 0, 707, 303, 0, 682, 643, 0, 680, 581, 392,
  0, 679, 550, 335, 0, 678, 527, 0, 677, 488, 269, 0, 676, 300, 0, 675, 301, 0, 644, 52, 0, 618,
  579, 0, 612, 20, 0, 586, 547, 0, 554, 515, 268, 0, 549, 360, 0, 548, 21, 0, 522, 483, 234, 0,
  519, 496, 270, 0, 518, 495, 53, 0, 517, 328, 0, 516, 237, 0, 490, 451, 78, 0, 487, 464, 0, 486,
  463, 51, 0, 485, 296, 0, 484, 205, 0, 465, 421, 0, 455, 432, 266, 0, 454, 295, 0, 453, 264, 0,
  452, 173, 0, 434, 390, 0, 423, 400, 48, 0, 422, 271, 0, 420, 141, 0, 419, 236, 0, 403, 359, 304,
  0, 402, 358, 0, 391, 368, 262, 0, 389, 238, 0, 388, 111, 0, 387, 204, 0, 372, 298, 243, 0, 371,
  327, 0, 370, 326, 23, 0, 357, 206, 0, 356, 81, 0, 355, 200, 0, 341, 227, 0, 340, 247, 0, 339,
  330, 231, 0, 338, 294, 239, 0, 325, 232, 0, 324, 167, 0, 323, 230, 0, 309, 240, 17, 0, 308, 277,
  0, 307, 276, 0, 306, 275, 0, 293, 202, 0, 292, 261, 0, 291, 260, 0, 279, 210, 0, 274, 228, 0,
  273, 186, 0, 263, 217, 208, 0, 245, 176, 0, 244, 213, 0, 241, 180, 0, 215, 163, 0, 211, 197, 142,
  0, 209, 178, 0, 207, 198, 0, 196, 90, 0, 195, 181, 172, 0, 185, 154, 0, 183, 174, 0, 179, 170,
  124, 0, 177, 168, 0, 175, 166, 0, 165, 149, 110, 0, 164, 77, 0, 155, 146, 0, 153, 144, 0, 151,
  131, 0, 148, 134, 0, 147, 138, 0, 145, 136, 0, 143, 112, 0, 140, 117, 35, 0, 135, 119, 80, 0,
  133, 89, 0, 132, 60, 0, 123, 114, 45, 0, 121, 99, 0, 116, 93, 47, 0, 115, 106, 0, 113, 104,
  58, 0, 108, 85, 0, 103, 87, 0, 102, 15, 0, 101, 59, 0, 100, 13, 0, 91, 82, 0, 84, 61,
  0, 83, 74, 0, 76, 67, 0, 71, 57, 0, 69, 46, 0, 55, 16, 0, 50, 27, 0, 44, 7, 0,
  42, 3, 0, 37, 14, 0]

theorem row31_9 :
    packedRimCheck ((0 : Fin 31),9) (remainingGap [8]) (degreeGapRows 31 (by decide) gapWords31_9) = true ∧
    packedRimBound ((0 : Fin 31),9) (remainingGap [8]) (degreeGapRows 31 (by decide) gapWords31_9) < densityBound 31+1 := by
  decide +kernel

def gapWords31_11 : List Nat := [
  899, 557, 333, 0, 868, 589, 0, 867, 525, 53, 0, 837, 648, 0, 836, 494, 52, 0, 835, 493, 0, 806,
  647, 488, 0, 805, 616, 0, 804, 462, 20, 0, 803, 461, 0, 775, 646, 487, 0, 774, 615, 456, 0, 773,
  584, 0, 772, 430, 0, 771, 429, 0, 744, 645, 0, 743, 614, 455, 0, 742, 583, 424, 0, 741, 558, 399,
  0, 740, 398, 0, 739, 397, 0, 712, 613, 0, 711, 582, 423, 0, 710, 551, 392, 0, 709, 526, 367, 0,
  708, 366, 0, 707, 365, 0, 680, 581, 0, 679, 550, 391, 0, 678, 527, 0, 677, 301, 0, 676, 332, 0,
  579, 300, 0, 552, 465, 0, 549, 360, 0, 548, 269, 0, 547, 268, 0, 520, 433, 0, 519, 496, 84, 0,
  518, 495, 83, 0, 517, 328, 0, 516, 237, 0, 515, 236, 0, 486, 463, 0, 485, 302, 0, 484, 205, 0,
  483, 204, 0, 464, 422, 335, 0, 454, 431, 295, 0, 453, 270, 0, 452, 173, 0, 451, 172, 0, 434, 305,
  0, 432, 390, 303, 0, 421, 238, 0, 420, 143, 0, 419, 142, 0, 403, 229, 0, 402, 296, 273, 0, 401,
  359, 272, 0, 400, 358, 271, 0, 389, 206, 0, 388, 113, 0, 387, 232, 0, 372, 260, 0, 371, 242, 0,
  370, 277, 0, 369, 276, 0, 368, 275, 0, 357, 264, 0, 356, 263, 0, 355, 262, 0, 341, 212, 0, 340,
  241, 0, 339, 327, 240, 0, 338, 326, 239, 0, 337, 325, 0, 336, 324, 0, 323, 245, 0, 309, 210, 0,
  308, 209, 200, 0, 307, 208, 199, 0, 306, 294, 207, 0, 293, 196, 0, 292, 197, 0, 243, 174, 37, 0,
  230, 175, 0, 228, 165, 0, 217, 178, 109, 0, 213, 144, 135, 0, 211, 167, 112, 0, 198, 180, 0, 186,
  177, 78, 0, 185, 176, 77, 0, 181, 82, 0, 179, 140, 92, 0, 168, 145, 90, 0, 166, 133, 0, 164,
  122, 0, 155, 146, 47, 0, 153, 114, 45, 0, 149, 110, 62, 0, 148, 136, 49, 0, 147, 108, 60, 0,
  134, 101, 0, 132, 69, 0, 123, 79, 0, 121, 71, 0, 117, 48, 5, 0, 116, 93, 0, 115, 76, 0,
  104, 58, 0, 103, 89, 80, 0, 102, 39, 0, 100, 13, 0, 85, 46, 0, 72, 17, 0, 70, 15, 0,
  59, 50, 0, 57, 18, 0, 40, 7, 0, 28, 19, 0, 25, 16, 0]

theorem row31_11 :
    packedRimCheck ((0 : Fin 31),11) (remainingGap [9, 8]) (degreeGapRows 31 (by decide) gapWords31_11) = true ∧
    packedRimBound ((0 : Fin 31),11) (remainingGap [9, 8]) (degreeGapRows 31 (by decide) gapWords31_11) < densityBound 31+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords31_12 : List Nat := [
  899, 334, 0, 868, 589, 0, 867, 304, 0, 837, 648, 0, 836, 557, 0, 835, 276, 0, 806, 647, 0, 805,
  616, 0, 804, 525, 0, 803, 306, 0, 775, 646, 0, 774, 615, 0, 773, 584, 0, 772, 493, 0, 771, 336,
  0, 744, 645, 0, 743, 614, 0, 742, 583, 0, 741, 558, 0, 740, 461, 0, 739, 366, 0, 712, 613, 0,
  711, 582, 0, 710, 551, 0, 709, 526, 0, 708, 429, 0, 680, 581, 0, 679, 550, 0, 678, 527, 0, 677,
  494, 0, 676, 397, 0, 644, 20, 0, 612, 333, 0, 580, 301, 0, 579, 83, 0, 552, 465, 0, 549, 462,
  0, 548, 269, 50, 0, 547, 113, 0, 520, 433, 0, 519, 496, 0, 518, 495, 0, 517, 430, 0, 516, 237,
  0, 515, 143, 0, 488, 401, 0, 487, 464, 0, 486, 463, 0, 485, 398, 0, 484, 205, 0, 483, 173, 0,
  456, 369, 0, 455, 432, 0, 454, 431, 0, 453, 302, 0, 452, 174, 0, 434, 230, 166, 0, 424, 337, 238,
  0, 423, 400, 0, 422, 399, 0, 421, 270, 0, 420, 144, 0, 403, 274, 231, 0, 402, 303, 0, 392, 293,
  0, 391, 368, 0, 390, 367, 0, 389, 206, 0, 388, 264, 0, 387, 263, 0, 372, 273, 0, 371, 360, 0,
  370, 359, 0, 358, 339, 0, 357, 338, 0, 356, 307, 200, 0, 355, 229, 165, 0, 340, 271, 0, 328, 241,
  0, 327, 308, 0, 326, 239, 0, 325, 197, 133, 110, 0, 324, 198, 0, 323, 259, 244, 0, 296, 217, 102,
  0, 295, 272, 0, 294, 207, 0, 291, 227, 163, 154, 0, 261, 242, 0, 243, 168, 89, 0, 240, 153, 84,
  0, 212, 167, 0, 211, 124, 69, 0, 210, 199, 0, 209, 186, 0, 208, 121, 0, 195, 131, 67, 3, 0,
  180, 141, 0, 179, 92, 0, 178, 123, 0, 177, 122, 0, 176, 77, 0, 175, 136, 37, 0, 148, 109, 0,
  147, 78, 0, 146, 91, 0, 145, 90, 0, 135, 101, 0, 134, 111, 0, 116, 93, 0, 115, 60, 0, 114,
  59, 0, 104, 81, 5, 0, 103, 80, 0, 99, 35, 0, 79, 70, 0, 72, 49, 0, 71, 48, 0, 62,
  51, 0, 61, 38, 0, 58, 47, 0, 57, 46, 0, 45, 6, 0, 40, 17, 0, 39, 16, 0, 28, 19,
  0, 27, 18, 0]

theorem row31_12 :
    packedRimCheck ((0 : Fin 31),12) (remainingGap [11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_12) = true ∧
    packedRimBound ((0 : Fin 31),12) (remainingGap [11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_12) < densityBound 31+1 := by
  decide +kernel

def gapWords31_13 : List Nat := [
  899, 335, 0, 868, 648, 488, 0, 867, 305, 0, 837, 647, 487, 0, 836, 616, 456, 0, 835, 307, 0, 806,
  646, 527, 0, 805, 615, 455, 0, 804, 584, 424, 0, 803, 337, 0, 775, 645, 526, 0, 774, 614, 495, 0,
  773, 583, 423, 0, 772, 552, 0, 771, 367, 0, 744, 644, 0, 743, 613, 494, 0, 742, 582, 463, 0, 741,
  558, 519, 0, 740, 520, 0, 712, 612, 0, 711, 581, 462, 0, 710, 551, 422, 0, 709, 430, 147, 0, 680,
  580, 0, 679, 550, 391, 0, 678, 518, 431, 0, 677, 398, 115, 0, 676, 25, 0, 579, 114, 0, 549, 360,
  0, 548, 145, 0, 547, 144, 0, 517, 334, 0, 516, 175, 0, 515, 174, 0, 496, 264, 0, 486, 399, 0,
  485, 302, 0, 465, 231, 0, 464, 392, 0, 454, 303, 0, 453, 270, 0, 434, 275, 0, 433, 304, 0, 432,
  273, 0, 421, 238, 0, 419, 232, 0, 403, 274, 0, 402, 328, 0, 401, 359, 272, 0, 400, 390, 271, 0,
  389, 369, 0, 388, 368, 0, 387, 230, 0, 371, 242, 0, 370, 296, 241, 0, 358, 338, 239, 0, 357, 217,
  0, 356, 199, 0, 355, 260, 0, 339, 240, 0, 327, 208, 0, 326, 207, 0, 325, 228, 0, 324, 259, 0,
  323, 198, 0, 295, 196, 0, 294, 227, 0, 292, 195, 0, 291, 185, 0, 262, 167, 0, 243, 124, 0, 211,
  142, 92, 0, 210, 200, 81, 0, 209, 154, 80, 0, 206, 51, 0, 179, 110, 60, 0, 178, 155, 49, 0,
  177, 168, 90, 0, 176, 153, 47, 0, 166, 131, 0, 164, 99, 0, 163, 68, 0, 146, 123, 0, 136, 71,
  0, 135, 121, 112, 0, 134, 122, 0, 132, 67, 0, 111, 102, 0, 104, 39, 0, 103, 91, 0, 100, 35,
  0, 89, 79, 0, 82, 62, 0, 78, 58, 0, 72, 17, 0, 70, 15, 0, 59, 50, 0, 57, 48, 0,
  46, 7, 0, 38, 3, 0, 28, 19, 0, 27, 18, 0]

theorem row31_13 :
    packedRimCheck ((0 : Fin 31),13) (remainingGap [12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_13) = true ∧
    packedRimBound ((0 : Fin 31),13) (remainingGap [12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_13) < densityBound 31+1 := by
  decide +kernel

def gapWords31_14 : List Nat := [
  899, 680, 0, 868, 679, 0, 867, 648, 0, 837, 678, 0, 836, 647, 0, 835, 616, 0, 806, 677, 0, 805,
  646, 0, 804, 615, 0, 803, 584, 0, 775, 676, 0, 774, 645, 0, 773, 614, 0, 772, 583, 0, 771, 552,
  0, 744, 675, 0, 743, 644, 0, 742, 613, 0, 741, 582, 0, 740, 551, 0, 739, 520, 0, 712, 643, 0,
  711, 612, 0, 710, 581, 0, 709, 550, 0, 708, 519, 0, 707, 488, 0, 611, 25, 0, 580, 146, 0, 579,
  145, 0, 549, 360, 177, 0, 548, 176, 0, 547, 175, 0, 527, 518, 0, 517, 328, 0, 516, 26, 0, 496,
  487, 0, 495, 486, 0, 485, 296, 0, 465, 456, 0, 464, 455, 0, 463, 454, 0, 453, 207, 0, 434, 335,
  0, 433, 424, 0, 432, 423, 0, 431, 422, 0, 421, 400, 0, 420, 399, 0, 419, 368, 0, 402, 303, 0,
  401, 392, 0, 391, 370, 0, 390, 369, 0, 389, 338, 0, 388, 200, 0, 387, 336, 0, 359, 304, 0, 358,
  271, 112, 0, 357, 306, 0, 356, 305, 0, 355, 229, 133, 0, 327, 272, 0, 326, 239, 80, 0, 325, 274,
  0, 324, 228, 185, 0, 323, 197, 101, 0, 295, 240, 0, 293, 227, 0, 292, 196, 155, 0, 291, 186, 0,
  273, 232, 0, 263, 242, 0, 261, 195, 0, 260, 164, 68, 0, 259, 103, 37, 0, 241, 154, 0, 231, 208,
  0, 210, 123, 0, 209, 122, 0, 199, 163, 0, 178, 91, 0, 168, 132, 0, 167, 131, 0, 165, 124, 0,
  153, 104, 0, 143, 99, 0, 136, 121, 0, 135, 92, 0, 113, 90, 0, 111, 72, 0, 100, 4, 0, 93,
  40, 0, 89, 50, 0, 82, 61, 0, 81, 60, 0, 79, 58, 0, 71, 62, 0, 69, 3, 0, 59, 7,
  0, 57, 48, 0, 47, 8, 0, 39, 16, 0, 27, 18, 0]

theorem row31_14 :
    packedRimCheck ((0 : Fin 31),14) (remainingGap [13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_14) = true ∧
    packedRimBound ((0 : Fin 31),14) (remainingGap [13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_14) < densityBound 31+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords31_15 : List Nat := [
  899, 711, 583, 0, 868, 710, 582, 0, 867, 679, 551, 0, 837, 709, 581, 0, 836, 678, 550, 0, 835, 647,
  519, 0, 806, 708, 0, 805, 677, 549, 0, 804, 646, 518, 0, 803, 615, 487, 0, 775, 707, 0, 774, 676,
  0, 773, 645, 517, 0, 772, 614, 486, 0, 743, 675, 0, 742, 644, 0, 741, 613, 485, 28, 0, 740, 456,
  0, 739, 26, 0, 612, 57, 0, 580, 177, 0, 579, 176, 0, 548, 27, 0, 496, 337, 0, 465, 336, 0,
  464, 455, 296, 0, 454, 432, 0, 453, 401, 0, 452, 400, 0, 451, 369, 0, 433, 424, 0, 423, 304, 294,
  0, 421, 232, 0, 420, 113, 0, 419, 262, 0, 392, 305, 293, 0, 391, 272, 40, 0, 389, 230, 0, 388,
  261, 0, 387, 217, 0, 360, 273, 0, 359, 240, 0, 358, 229, 0, 357, 260, 0, 356, 197, 0, 355, 198,
  0, 328, 241, 186, 0, 327, 228, 0, 326, 259, 0, 325, 196, 0, 324, 165, 0, 323, 166, 0, 292, 133,
  0, 291, 134, 0, 264, 227, 0, 209, 200, 122, 0, 208, 185, 49, 0, 195, 38, 0, 168, 131, 0, 164,
  37, 0, 163, 6, 0, 154, 104, 0, 153, 144, 0, 136, 99, 0, 132, 5, 0, 124, 102, 0, 121, 112,
  69, 0, 101, 4, 0, 92, 72, 0, 90, 81, 8, 0, 89, 80, 0, 70, 3, 0]

theorem row31_15 :
    packedRimCheck ((0 : Fin 31),15) (remainingGap [14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_15) = true ∧
    packedRimBound ((0 : Fin 31),15) (remainingGap [14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_15) < densityBound 31+1 := by
  decide +kernel

def gapWords31_2 : List Nat := [
  837, 648, 0, 806, 647, 0, 805, 616, 0, 775, 646, 0, 774, 615, 0, 773, 584, 0, 744, 645, 0, 743,
  614, 0, 742, 583, 0, 741, 552, 0, 740, 57, 0, 712, 613, 0, 711, 582, 0, 710, 551, 0, 709, 520,
  0, 680, 581, 0, 679, 550, 0, 678, 519, 0, 677, 488, 0, 549, 360, 0, 518, 359, 0, 517, 328, 0,
  487, 358, 0, 486, 327, 0, 485, 296, 0, 456, 357, 0, 455, 326, 0, 454, 295, 0, 453, 264, 0, 424,
  325, 0, 423, 294, 0, 422, 263, 0, 421, 232, 0, 392, 293, 0, 391, 262, 0, 390, 231, 0, 389, 200,
  0, 261, 72, 0, 230, 71, 0, 229, 40, 0, 217, 166, 0, 199, 70, 0, 198, 39, 0, 197, 8, 0,
  186, 135, 0, 185, 134, 0, 168, 69, 0, 167, 38, 0, 155, 104, 0, 154, 103, 0, 153, 102, 0, 136,
  37, 0, 124, 25, 0, 89, 7, 0, 58, 6, 0]

theorem row31_2 :
    packedRimCheck ((0 : Fin 31),2) (remainingGap [15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_2) = true ∧
    packedRimBound ((0 : Fin 31),2) (remainingGap [15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_2) < densityBound 31+1 := by
  decide +kernel

def gapWords31_3 : List Nat := [
  837, 648, 0, 806, 647, 0, 805, 616, 0, 775, 646, 0, 774, 615, 0, 773, 584, 0, 772, 58, 0, 744,
  645, 0, 743, 614, 0, 742, 583, 0, 741, 552, 0, 712, 613, 0, 711, 582, 0, 710, 551, 0, 709, 520,
  0, 680, 581, 0, 679, 550, 0, 678, 519, 0, 677, 488, 0, 549, 360, 0, 518, 359, 0, 517, 328, 0,
  487, 358, 0, 486, 327, 0, 485, 296, 0, 456, 357, 0, 455, 326, 0, 454, 295, 0, 453, 264, 0, 424,
  325, 0, 423, 294, 0, 422, 263, 0, 421, 232, 0, 392, 293, 0, 391, 262, 0, 390, 231, 0, 389, 200,
  0, 261, 72, 0, 230, 71, 0, 229, 40, 0, 217, 167, 0, 199, 70, 0, 198, 39, 0, 197, 8, 0,
  186, 136, 0, 185, 135, 0, 168, 69, 0, 166, 7, 0, 155, 103, 0, 154, 104, 0, 153, 101, 0, 124,
  25, 0, 90, 38, 0, 89, 37, 0, 57, 5, 0]

theorem row31_3 :
    packedRimCheck ((0 : Fin 31),3) (remainingGap [2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_3) = true ∧
    packedRimBound ((0 : Fin 31),3) (remainingGap [2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_3) < densityBound 31+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords31_4 : List Nat := [
  837, 648, 0, 806, 647, 0, 805, 616, 0, 775, 646, 0, 774, 615, 0, 773, 584, 0, 744, 645, 0, 743,
  614, 0, 742, 583, 0, 741, 552, 0, 712, 613, 0, 711, 582, 0, 710, 551, 0, 709, 520, 0, 680, 581,
  0, 679, 550, 0, 678, 519, 0, 677, 488, 0, 549, 360, 0, 518, 359, 0, 517, 328, 0, 487, 358, 0,
  486, 327, 0, 485, 296, 0, 456, 357, 0, 455, 326, 0, 454, 295, 0, 453, 264, 0, 424, 325, 0, 423,
  294, 0, 422, 263, 0, 421, 232, 0, 392, 293, 0, 391, 262, 0, 390, 231, 0, 389, 200, 0, 261, 72,
  0, 230, 71, 0, 229, 103, 0, 217, 168, 0, 199, 70, 0, 198, 102, 0, 197, 101, 0, 186, 134, 0,
  185, 136, 0, 167, 69, 0, 166, 7, 0, 155, 26, 0, 154, 25, 0, 135, 6, 0, 123, 40, 0, 122,
  39, 0, 121, 38, 0, 90, 8, 0, 89, 37, 0]

theorem row31_4 :
    packedRimCheck ((0 : Fin 31),4) (remainingGap [3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_4) = true ∧
    packedRimBound ((0 : Fin 31),4) (remainingGap [3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_4) < densityBound 31+1 := by
  decide +kernel

def gapWords31_5 : List Nat := [
  806, 647, 0, 775, 646, 0, 774, 615, 0, 744, 154, 0, 743, 614, 0, 742, 583, 0, 712, 90, 0, 711,
  582, 0, 710, 551, 0, 679, 550, 0, 678, 519, 0, 648, 26, 0, 616, 487, 0, 584, 455, 0, 552, 423,
  0, 520, 391, 0, 518, 359, 0, 486, 327, 0, 454, 295, 0, 422, 263, 0, 390, 231, 0, 358, 199, 0,
  326, 167, 0, 262, 103, 0, 230, 71, 0, 200, 39, 0, 186, 134, 0, 166, 7, 0, 122, 104, 0]

theorem row31_5 :
    packedRimCheck ((0 : Fin 31),5) (remainingGap [4, 3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_5) = true ∧
    packedRimBound ((0 : Fin 31),5) (remainingGap [4, 3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_5) < densityBound 31+1 := by
  decide +kernel

def gapWords31_6 : List Nat := [
  775, 616, 0, 744, 615, 0, 743, 584, 0, 712, 583, 0, 711, 552, 0, 680, 551, 0, 679, 520, 0, 648,
  519, 0, 647, 488, 0, 487, 328, 0, 456, 327, 0, 455, 296, 0, 424, 295, 0, 423, 264, 0, 392, 263,
  0, 391, 232, 0, 360, 231, 0, 359, 200, 0, 217, 135, 0, 199, 40, 0, 186, 104, 0, 185, 168, 0,
  167, 154, 0, 153, 72, 0, 121, 39, 0, 103, 90, 0, 71, 58, 0]

theorem row31_6 :
    packedRimCheck ((0 : Fin 31),6) (remainingGap [5, 4, 3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_6) = true ∧
    packedRimBound ((0 : Fin 31),6) (remainingGap [5, 4, 3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_6) < densityBound 31+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def gapWords31_7 : List Nat := [
]

theorem row31_7 :
    packedRimCheck ((0 : Fin 31),7) (remainingGap [6, 5, 4, 3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_7) = true ∧
    packedRimBound ((0 : Fin 31),7) (remainingGap [6, 5, 4, 3, 2, 15, 14, 13, 12, 11, 9, 8]) (degreeGapRows 31 (by decide) gapWords31_7) < densityBound 31+1 := by
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000

theorem degreeGapCertificate23 :
    ∃ data, checkGapEliminations 23 (densityBound 23+1) (by decide) [] data = true := by
  refine ⟨[(3,gapWords23_3), (4,gapWords23_4), (5,gapWords23_5), (6,gapWords23_6), (7,gapWords23_7), (8,gapWords23_8), (9,gapWords23_9), (11,gapWords23_11), (2,gapWords23_2)],?_⟩
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [] 3 (by decide) gapWords23_3 _ row23_3.1 row23_3.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [3] 4 (by decide) gapWords23_4 _ row23_4.1 row23_4.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [4, 3] 5 (by decide) gapWords23_5 _ row23_5.1 row23_5.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [5, 4, 3] 6 (by decide) gapWords23_6 _ row23_6.1 row23_6.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [6, 5, 4, 3] 7 (by decide) gapWords23_7 _ row23_7.1 row23_7.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [7, 6, 5, 4, 3] 8 (by decide) gapWords23_8 _ row23_8.1 row23_8.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [8, 7, 6, 5, 4, 3] 9 (by decide) gapWords23_9 _ row23_9.1 row23_9.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [9, 8, 7, 6, 5, 4, 3] 11 (by decide) gapWords23_11 _ row23_11.1 row23_11.2 ?_
  refine checkGapEliminations_step (n := 23) (floor := densityBound 23+1) (by decide) [11, 9, 8, 7, 6, 5, 4, 3] 2 (by decide) gapWords23_2 _ row23_2.1 row23_2.2 ?_
  decide +kernel

theorem degreeGapCertificate24 :
    ∃ data, checkGapEliminations 24 (densityBound 24+1) (by decide) [] data = true := by
  refine ⟨[(2,gapWords24_2), (4,gapWords24_4), (6,gapWords24_6), (8,gapWords24_8), (12,gapWords24_12)],?_⟩
  refine checkGapEliminations_step (n := 24) (floor := densityBound 24+1) (by decide) [] 2 (by decide) gapWords24_2 _ row24_2.1 row24_2.2 ?_
  refine checkGapEliminations_step (n := 24) (floor := densityBound 24+1) (by decide) [2] 4 (by decide) gapWords24_4 _ row24_4.1 row24_4.2 ?_
  refine checkGapEliminations_step (n := 24) (floor := densityBound 24+1) (by decide) [4, 2] 6 (by decide) gapWords24_6 _ row24_6.1 row24_6.2 ?_
  refine checkGapEliminations_step (n := 24) (floor := densityBound 24+1) (by decide) [6, 4, 2] 8 (by decide) gapWords24_8 _ row24_8.1 row24_8.2 ?_
  refine checkGapEliminations_step (n := 24) (floor := densityBound 24+1) (by decide) [8, 6, 4, 2] 12 (by decide) gapWords24_12 _ row24_12.1 row24_12.2 ?_
  decide +kernel

theorem degreeGapCertificate25 :
    ∃ data, checkGapEliminations 25 (densityBound 25+1) (by decide) [] data = true := by
  refine ⟨[(2,gapWords25_2), (3,gapWords25_3), (4,gapWords25_4), (5,gapWords25_5), (6,gapWords25_6), (7,gapWords25_7), (8,gapWords25_8), (9,gapWords25_9), (11,gapWords25_11), (12,gapWords25_12)],?_⟩
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [] 2 (by decide) gapWords25_2 _ row25_2.1 row25_2.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [2] 3 (by decide) gapWords25_3 _ row25_3.1 row25_3.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [3, 2] 4 (by decide) gapWords25_4 _ row25_4.1 row25_4.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [4, 3, 2] 5 (by decide) gapWords25_5 _ row25_5.1 row25_5.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [5, 4, 3, 2] 6 (by decide) gapWords25_6 _ row25_6.1 row25_6.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [6, 5, 4, 3, 2] 7 (by decide) gapWords25_7 _ row25_7.1 row25_7.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [7, 6, 5, 4, 3, 2] 8 (by decide) gapWords25_8 _ row25_8.1 row25_8.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [8, 7, 6, 5, 4, 3, 2] 9 (by decide) gapWords25_9 _ row25_9.1 row25_9.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [9, 8, 7, 6, 5, 4, 3, 2] 11 (by decide) gapWords25_11 _ row25_11.1 row25_11.2 ?_
  refine checkGapEliminations_step (n := 25) (floor := densityBound 25+1) (by decide) [11, 9, 8, 7, 6, 5, 4, 3, 2] 12 (by decide) gapWords25_12 _ row25_12.1 row25_12.2 ?_
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000

theorem degreeGapCertificate26 :
    ∃ data, checkGapEliminations 26 (densityBound 26+1) (by decide) [] data = true := by
  refine ⟨[(2,gapWords26_2), (4,gapWords26_4), (6,gapWords26_6), (8,gapWords26_8), (12,gapWords26_12)],?_⟩
  refine checkGapEliminations_step (n := 26) (floor := densityBound 26+1) (by decide) [] 2 (by decide) gapWords26_2 _ row26_2.1 row26_2.2 ?_
  refine checkGapEliminations_step (n := 26) (floor := densityBound 26+1) (by decide) [2] 4 (by decide) gapWords26_4 _ row26_4.1 row26_4.2 ?_
  refine checkGapEliminations_step (n := 26) (floor := densityBound 26+1) (by decide) [4, 2] 6 (by decide) gapWords26_6 _ row26_6.1 row26_6.2 ?_
  refine checkGapEliminations_step (n := 26) (floor := densityBound 26+1) (by decide) [6, 4, 2] 8 (by decide) gapWords26_8 _ row26_8.1 row26_8.2 ?_
  refine checkGapEliminations_step (n := 26) (floor := densityBound 26+1) (by decide) [8, 6, 4, 2] 12 (by decide) gapWords26_12 _ row26_12.1 row26_12.2 ?_
  decide +kernel

theorem degreeGapCertificate27 :
    ∃ data, checkGapEliminations 27 (densityBound 27+1) (by decide) [] data = true := by
  refine ⟨[(2,gapWords27_2), (3,gapWords27_3), (4,gapWords27_4), (5,gapWords27_5), (6,gapWords27_6), (7,gapWords27_7), (8,gapWords27_8), (9,gapWords27_9), (11,gapWords27_11), (12,gapWords27_12), (13,gapWords27_13)],?_⟩
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [] 2 (by decide) gapWords27_2 _ row27_2.1 row27_2.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [2] 3 (by decide) gapWords27_3 _ row27_3.1 row27_3.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [3, 2] 4 (by decide) gapWords27_4 _ row27_4.1 row27_4.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [4, 3, 2] 5 (by decide) gapWords27_5 _ row27_5.1 row27_5.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [5, 4, 3, 2] 6 (by decide) gapWords27_6 _ row27_6.1 row27_6.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [6, 5, 4, 3, 2] 7 (by decide) gapWords27_7 _ row27_7.1 row27_7.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [7, 6, 5, 4, 3, 2] 8 (by decide) gapWords27_8 _ row27_8.1 row27_8.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [8, 7, 6, 5, 4, 3, 2] 9 (by decide) gapWords27_9 _ row27_9.1 row27_9.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [9, 8, 7, 6, 5, 4, 3, 2] 11 (by decide) gapWords27_11 _ row27_11.1 row27_11.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [11, 9, 8, 7, 6, 5, 4, 3, 2] 12 (by decide) gapWords27_12 _ row27_12.1 row27_12.2 ?_
  refine checkGapEliminations_step (n := 27) (floor := densityBound 27+1) (by decide) [12, 11, 9, 8, 7, 6, 5, 4, 3, 2] 13 (by decide) gapWords27_13 _ row27_13.1 row27_13.2 ?_
  decide +kernel

theorem degreeGapCertificate28 :
    ∃ data, checkGapEliminations 28 (densityBound 28+1) (by decide) [] data = true := by
  refine ⟨[(4,gapWords28_4), (6,gapWords28_6), (8,gapWords28_8), (12,gapWords28_12), (14,gapWords28_14), (2,gapWords28_2)],?_⟩
  refine checkGapEliminations_step (n := 28) (floor := densityBound 28+1) (by decide) [] 4 (by decide) gapWords28_4 _ row28_4.1 row28_4.2 ?_
  refine checkGapEliminations_step (n := 28) (floor := densityBound 28+1) (by decide) [4] 6 (by decide) gapWords28_6 _ row28_6.1 row28_6.2 ?_
  refine checkGapEliminations_step (n := 28) (floor := densityBound 28+1) (by decide) [6, 4] 8 (by decide) gapWords28_8 _ row28_8.1 row28_8.2 ?_
  refine checkGapEliminations_step (n := 28) (floor := densityBound 28+1) (by decide) [8, 6, 4] 12 (by decide) gapWords28_12 _ row28_12.1 row28_12.2 ?_
  refine checkGapEliminations_step (n := 28) (floor := densityBound 28+1) (by decide) [12, 8, 6, 4] 14 (by decide) gapWords28_14 _ row28_14.1 row28_14.2 ?_
  refine checkGapEliminations_step (n := 28) (floor := densityBound 28+1) (by decide) [14, 12, 8, 6, 4] 2 (by decide) gapWords28_2 _ row28_2.1 row28_2.2 ?_
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000

theorem degreeGapCertificate31 :
    ∃ data, checkGapEliminations 31 (densityBound 31+1) (by decide) [] data = true := by
  refine ⟨[(8,gapWords31_8), (9,gapWords31_9), (11,gapWords31_11), (12,gapWords31_12), (13,gapWords31_13), (14,gapWords31_14), (15,gapWords31_15), (2,gapWords31_2), (3,gapWords31_3), (4,gapWords31_4), (5,gapWords31_5), (6,gapWords31_6), (7,gapWords31_7)],?_⟩
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [] 8 (by decide) gapWords31_8 _ row31_8.1 row31_8.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [8] 9 (by decide) gapWords31_9 _ row31_9.1 row31_9.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [9, 8] 11 (by decide) gapWords31_11 _ row31_11.1 row31_11.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [11, 9, 8] 12 (by decide) gapWords31_12 _ row31_12.1 row31_12.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [12, 11, 9, 8] 13 (by decide) gapWords31_13 _ row31_13.1 row31_13.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [13, 12, 11, 9, 8] 14 (by decide) gapWords31_14 _ row31_14.1 row31_14.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [14, 13, 12, 11, 9, 8] 15 (by decide) gapWords31_15 _ row31_15.1 row31_15.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [15, 14, 13, 12, 11, 9, 8] 2 (by decide) gapWords31_2 _ row31_2.1 row31_2.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [2, 15, 14, 13, 12, 11, 9, 8] 3 (by decide) gapWords31_3 _ row31_3.1 row31_3.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [3, 2, 15, 14, 13, 12, 11, 9, 8] 4 (by decide) gapWords31_4 _ row31_4.1 row31_4.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [4, 3, 2, 15, 14, 13, 12, 11, 9, 8] 5 (by decide) gapWords31_5 _ row31_5.1 row31_5.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [5, 4, 3, 2, 15, 14, 13, 12, 11, 9, 8] 6 (by decide) gapWords31_6 _ row31_6.1 row31_6.2 ?_
  refine checkGapEliminations_step (n := 31) (floor := densityBound 31+1) (by decide) [6, 5, 4, 3, 2, 15, 14, 13, 12, 11, 9, 8] 7 (by decide) gapWords31_7 _ row31_7.1 row31_7.2 ?_
  decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false

/-- Orders covered by the high-minimum-degree stage of the hereditary proof. -/
def degreeThresholdOrder (n : Nat) : Prop := (23≤n ∧ n≤28) ∨ n=31

instance (n : Nat) : Decidable (degreeThresholdOrder n) := by
  unfold degreeThresholdOrder
  infer_instance

/-- At the hereditary density thresholds, a spanning cycle forces
bipartiteness in the absence of an eleven-cycle. -/
theorem bipartite_of_hamiltonian_at_density_threshold {G : Graph n}
    (orders : degreeThresholdOrder n) (dense : densityBound n < G.edgeCount)
    (avoid : ¬ ContainsC11 G) (cycle : Fin n → Fin n) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) : G.Bipartite := by
  have casesN : n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=31 := by
    unfold degreeThresholdOrder at orders
    omega
  have lo : 12≤n := by unfold degreeThresholdOrder at orders; omega
  have certificate : ∃ data, checkGapEliminations n (densityBound n+1) (by omega) [] data = true := by
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact degreeGapCertificate23
    · exact degreeGapCertificate24
    · exact degreeGapCertificate25
    · exact degreeGapCertificate26
    · exact degreeGapCertificate27
    · exact degreeGapCertificate28
    · exact degreeGapCertificate31
  obtain ⟨data,h⟩ := certificate
  refine bipartite_of_certified_dense_rim lo (floor:=densityBound n+1) ?_ data
    h cycle inj rim (by omega) avoid
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

/-- Enumerate the compatible selections that can still reach the required size. -/
def rimSelectionsCheck [BEq V] (compatible : V → V → Bool)
    (accept : List V → Bool) (minimum : Nat) : Nat → List V → List V → Bool
  | 0, selected, options =>
      if selected.length + options.length < minimum then true
      else options.isEmpty && accept selected
  | fuel+1, selected, options =>
      if selected.length + options.length < minimum then true
      else match options with
        | [] => accept selected
        | x :: xs =>
          rimSelectionsCheck compatible accept minimum fuel selected xs &&
          rimSelectionsCheck compatible accept minimum fuel (selected++[x]) (xs.filter (compatible x))

theorem rimSelectionsCheck_sound [BEq V] (compatible : V → V → Bool)
    (accept : List V → Bool) (minimum : Nat) (present : V → Bool)
    (allowed : ∀ x y, present x = true → present y = true → compatible x y = true)
    (fuel : Nat) (selected options : List V)
    (large : minimum ≤ (selected ++ options.filter present).length)
    (check : rimSelectionsCheck compatible accept minimum fuel selected options = true) :
    accept (selected++options.filter present) = true := by
  have bound (A B : List V) (floor : minimum ≤ (A ++ B.filter present).length) :
      minimum ≤ A.length + B.length := by
    simp only [List.length_append] at floor
    have small := List.length_filter_le present B
    omega
  induction fuel generalizing selected options with
  | zero =>
    simp only [rimSelectionsCheck, ite_eq_right (Nat.not_lt_of_ge (bound _ _ large))] at check
    obtain ⟨empty, result⟩ := Bool.and_eq_true_iff.mp check
    have eq := List.isEmpty_iff.mp empty
    simpa [eq] using result
  | succ fuel ih =>
    simp only [rimSelectionsCheck, ite_eq_right (Nat.not_lt_of_ge (bound _ _ large))] at check
    cases options with
    | nil => simpa using check
    | cons x tail =>
      obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp check
      cases h : present x
      · simpa [List.filter_cons,h] using ih selected tail (by simpa [List.filter_cons,h] using large) off
      · have remove : (tail.filter (compatible x)).filter present = tail.filter present := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro z _
          cases h' : present z
          · simp
          · simp [allowed x z h h']
        have equal : (selected++[x])++(tail.filter (compatible x)).filter present =
            selected++(x::tail).filter present := by simp [h,remove,List.append_assoc]
        rw [←equal]
        exact ih _ _ (by rwa [equal]) on

/-- Search for a vertex-simple route in a graph with prescribed neighbours. -/
def rimRoute [BEq V] (neighbours : V → List V) (finish : V) : Nat → V → List V → Bool
  | 0, start, _ => start == finish
  | fuel+1, start, seen =>
    (neighbours start).any fun v => !seen.contains v &&
      rimRoute neighbours finish fuel v (v::seen)

private theorem rimRoute_extension [BEq V] [LawfulBEq V] {G : Graph n} (labels : V → Fin n)
    (injective : Function.Injective labels) (neighbours : V → List V)
    (sound : ∀ x y, y∈neighbours x → G.Adj (labels x) (labels y))
    (finish : V) (fuel : Nat) (current : V) (seen : List V)
    {d : Nat} {start : Fin n} (P : G.SimplePath d start (labels current))
    (covers : ∀ i, ∃ x∈seen, P.vertex i=labels x)
    (check : rimRoute neighbours finish fuel current seen = true) :
    ∃ Q : G.SimplePath (d+fuel) start (labels finish), ∀ i, ∃ x, Q.vertex i=labels x := by
  induction fuel generalizing current seen d with
  | zero =>
    have same : current=finish := beq_iff_eq.mp check
    subst current
    exact ⟨P,fun i => (covers i).imp (fun _ spec => spec.2)⟩
  | succ fuel ih =>
    obtain ⟨x,mem,ok⟩ := List.any_eq_true.mp check
    obtain ⟨fresh,next⟩ := Bool.and_eq_true_iff.mp ok
    have outside : x∉seen := by simpa [List.contains_iff_mem] using fresh
    let Q := P.snoc (labels x) (fun i eq => by
      obtain ⟨y,hy,h⟩ := covers i
      exact outside (injective (eq.symm.trans h) ▸ hy)) (sound _ _ mem)
    have extend (i : Fin (d+2)) : ∃ y∈x::seen, Q.vertex i=labels y := by
      induction i using Fin.lastCases with
      | last => exact ⟨x,by simp,by simp [Q,Graph.SimplePath.snoc]⟩
      | cast i =>
        obtain ⟨y,hy,eq⟩ := covers i
        exact ⟨y,List.mem_cons_of_mem _ hy,by simpa [Q,Graph.SimplePath.snoc] using eq⟩
    let witness (k : Nat) := ∃ Z : G.SimplePath k start (labels finish),
      ∀ i, ∃ y, Z.vertex i = labels y
    exact Eq.mp (congrArg witness (show d+1+fuel=d+(fuel+1) by omega)) (ih x (x::seen) Q extend next)

theorem rimRoute_sound [BEq V] [LawfulBEq V] {G : Graph n} (labels : V → Fin n)
    (injective : Function.Injective labels) (neighbours : V → List V)
    (sound : ∀ x y, y∈neighbours x → G.Adj (labels x) (labels y))
    {length : Nat} {a b : V} (check : rimRoute neighbours b length a [a] = true) :
    ∃ P : G.SimplePath length (labels a) (labels b), ∀ i, ∃ x, P.vertex i = labels x := by
  let witness (k : Nat) := ∃ Z : G.SimplePath k (labels a) (labels b),
    ∀ i, ∃ y, Z.vertex i=labels y
  have h : witness (0+length) := rimRoute_extension labels injective neighbours sound b length
    a [a] (Graph.SimplePath.single G (labels a)) (fun _ => ⟨a,by simp,rfl⟩) check
  exact Eq.mp (congrArg witness (Nat.zero_add length)) h

/-- The fixed edges on a cyclic order, with an optional distinguished chord. -/
def prescribedRimNeighbours (root : Option (Fin m × Fin m)) (i : Fin m) : List (Fin m) :=
  [cycleStep i 1,cycleStep i (m-1)] ++ root.toList.flatMap (fun (a,b) =>
    (if i=a then [b] else []) ++ (if i=b then [a] else []))

theorem prescribedRimNeighbours_sound {G : Graph n} (cycle : Fin m → Fin n)
    (large : 2≤m) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (root : Option (Fin m × Fin m))
    (adj : ∀ e, root=some e → G.Adj (cycle e.1) (cycle e.2)) :
    ∀ i j, j∈prescribedRimNeighbours root i → G.Adj (cycle i) (cycle j) := by
  intro i j mem
  rcases List.mem_append.mp mem with near | across
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at near
    rcases near with rfl | rfl
    · exact rim i
    · have eq : cycleStep (cycleStep i (m-1)) 1=i := by
        rw [cycleStep_add,show m-1+1=m by omega,cycleStep_period]
      have back := rim (cycleStep i (m-1))
      rw [eq] at back
      exact G.symmetric back
  · obtain ⟨⟨a,b⟩,hx,hj⟩ := List.mem_flatMap.mp across
    have edge : G.Adj (cycle a) (cycle b) := adj _ (by simpa using hx)
    rcases List.mem_append.mp hj with hj | hj
    · by_cases yes : i=a
      · simp [yes] at hj
        exact yes.symm ▸ hj.symm ▸ edge
      · simp [yes] at hj
    · by_cases yes : i=b
      · simp [yes] at hj
        exact yes.symm ▸ hj.symm ▸ G.symmetric edge
      · simp [yes] at hj

/-- The cyclic template extended by one vertex and its chosen contacts. -/
def outsideRimNeighbours (root : Option (Fin m × Fin m)) (contacts : List (Fin m)) :
    Option (Fin m) → List (Option (Fin m))
  | none => contacts.map some
  | some i => (prescribedRimNeighbours root i).map some ++
      (if contacts.contains i then [none] else [])

theorem outsideRimNeighbours_sound {G : Graph n} (cycle : Fin m → Fin n)
    (large : 2≤m) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (root : Option (Fin m × Fin m))
    (adj : ∀ e, root=some e → G.Adj (cycle e.1) (cycle e.2))
    (contacts : List (Fin m)) (v : Fin n)
    (joins : ∀ i∈contacts, G.Adj v (cycle i)) :
    ∀ i j, j∈outsideRimNeighbours root contacts i →
      G.Adj (i.elim v cycle) (j.elim v cycle) := by
  intro i j mem
  cases i with
  | none =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact joins q hq
  | some i =>
    rcases List.mem_append.mp mem with core | out
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp core
      exact prescribedRimNeighbours_sound cycle large rim root adj i q hq
    · change j ∈ (if contacts.contains i then [none] else []) at out
      split at out
      · rename_i hit
        have eq : j = none := List.mem_singleton.mp out
        subst j
        exact G.symmetric (joins i (List.contains_iff_mem.mp hit))
      · simp at out

theorem outside_rim_labels_injective {cycle : Fin m → Fin n}
    (injective : Function.Injective cycle) {v : Fin n} (outside : ∀ i, v≠cycle i) :
    Function.Injective (fun a : Option (Fin m) => a.elim v cycle) := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact False.elim (outside _ eq)
  · exact False.elim (outside _ eq.symm)
  · exact congrArg some (injective eq)

/-- The bounds on contacts apply to every completion of the partial
exterior graph. Possible edges bound its degrees and edge count, while
only chosen edges are used to certify paths. -/
private abbrev ExteriorEdge (r : Nat) := Fin r × Fin r

private def outsideAdj (edges : List (ExteriorEdge r)) (x y : Fin r) : Bool :=
  edges.contains (x,y) || edges.contains (y,x)

private def neededContacts (edges : List (ExteriorEdge r)) (minimum : Nat) (x : Fin r) : Nat :=
  minimum - (List.finRange r).countP (outsideAdj edges x)

private def adjacencyLimits (edges : List (ExteriorEdge r)) : List (Fin r × Fin r × Nat) :=
  edges.flatMap fun (x,y) => [(x,y,1), (y,x,1)]

private def exteriorWalks (edges : List (ExteriorEdge r)) (start : Fin r) :
    Nat → (current : Fin r) → (used : List (Fin r)) → List (Fin r × Fin r × Nat)
  | 0, _, _ => []
  | fuel + 1, current, used =>
    ((List.finRange r).filter fun v => !used.contains v && outsideAdj edges current v).flatMap fun v =>
      (start, v, used.length) :: exteriorWalks edges start fuel v (v :: used)

private def exteriorLimits (edges : List (ExteriorEdge r)) : List (Fin r × Fin r × Nat) :=
  (List.finRange r).flatMap fun start => exteriorWalks edges start (r - 1) start [start]

/-- A bound on contacts at one endpoint of a known exterior path
when the other endpoint has sufficiently many contacts. -/
abbrev ContactRule := Nat × Nat × Nat

private def clampContacts (rules : List ContactRule) (length other upper : Nat) : Nat :=
  rules.foldl (fun cap rule => if rule.1=length ∧ rule.2.1≤other then min cap rule.2.2 else cap) upper

/-- The path contact estimates used by the exterior search. -/
def PathContactBounds (L : Nat) (rules : List ContactRule) (actual : Fin r → Nat)
    (length : Nat) (a b : Fin r) : Prop :=
  2 * actual a + actual b + (length-1) ≤ L ∧
  ∀ rule ∈ rules, rule.1=length →
    (rule.2.1≤actual a → actual b≤rule.2.2) ∧ (rule.2.1≤actual b → actual a≤rule.2.2)

private theorem clampContacts_sound (rules : List ContactRule) (length other upper actual : Nat)
    (high : actual≤upper) (valid : ∀ rule∈rules, rule.1=length → rule.2.1≤other → actual≤rule.2.2) :
    actual≤clampContacts rules length other upper := by
  induction rules generalizing upper with
  | nil => exact high
  | cons rule rest ih =>
    unfold clampContacts
    simp only [List.foldl_cons]
    apply ih _ _ (fun r h => valid r (List.mem_cons_of_mem _ h))
    split
    · rename_i matchRule
      exact Nat.le_min.mpr ⟨high, valid rule (by simp) matchRule.1 matchRule.2⟩
    · exact high

private def upperContacts (L cap : Nat) (rules : List ContactRule) (lower : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat)) (x : Fin r) : Nat :=
  limits.foldl (fun high (a,b,length) =>
      if a == x then min high (clampContacts rules length (lower b) ((L + 1 - length - lower b) / 2))
      else if b == x then min high (clampContacts rules length (lower a) (L + 1 - length - 2 * lower a))
      else high) cap

private def insufficientContacts (L cap need edges : Nat) (rules : List ContactRule) (lower : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat)) : Bool :=
  let upper := upperContacts L cap rules lower limits
  (List.finRange r).any (fun x => decide (upper x < lower x)) ||
    decide (edges + ((List.finRange r).map upper).sum < need)

private def exteriorBlocked (L r d cap need : Nat) (rules : List ContactRule) (chosen options : List (ExteriorEdge r)) : Bool :=
  let possible := chosen ++ options
  let lower := neededContacts possible d
  possible.isEmpty ||
    insufficientContacts L cap need possible.length rules lower [] ||
    insufficientContacts L cap need possible.length rules lower (adjacencyLimits chosen) ||
    insufficientContacts L cap need possible.length rules lower (exteriorLimits chosen)

private def exteriorSearch (L r d cap need : Nat) (rules : List ContactRule) (chosen : List (ExteriorEdge r)) :
    List (ExteriorEdge r) → Bool
  | [] => exteriorBlocked L r d cap need rules chosen []
  | e :: options => exteriorBlocked L r d cap need rules chosen (e :: options) ||
    (exteriorSearch L r d cap need rules chosen options &&
      exteriorSearch L r d cap need rules (chosen ++ [e]) options)

def exteriorCheck (L r d cap need : Nat) (rules : List ContactRule)
    (options : List (Fin r × Fin r)) : Bool :=
  exteriorSearch L r d cap need rules [] options

private theorem orderedPair_mem {x y : Fin r} (small : x < y) :
    (x,y) ∈ edgePairs r :=
  List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_map.mpr
    ⟨y, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true small⟩, rfl⟩⟩

private noncomputable def chosenExteriorEdges (G : Graph r) : List (ExteriorEdge r) := by
  classical
  exact (edgePairs r).filter fun e => decide (G.Adj e.1 e.2)

private theorem outsideAdj_chosen {G : Graph r} (x y : Fin r) :
    outsideAdj (chosenExteriorEdges G) x y = true ↔ G.Adj x y := by
  classical
  simp only [outsideAdj, Bool.or_eq_true, List.contains_iff_mem, chosenExteriorEdges,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨_, edge⟩ | ⟨_, edge⟩)
    · exact edge
    · exact G.symmetric edge
  · intro edge
    have ne : x ≠ y := fun eq => G.loopless x (eq ▸ edge)
    have order : x < y ∨ y < x := by
      have neq : x.val ≠ y.val := fun h => ne (Fin.ext h)
      change x.val < y.val ∨ y.val < x.val
      omega
    rcases order with left | right
    · exact Or.inl ⟨orderedPair_mem left, edge⟩
    · exact Or.inr ⟨orderedPair_mem right, G.symmetric edge⟩

private theorem exteriorWalks_sound {G : Graph r} {edges : List (ExteriorEdge r)}
    (sound : ∀ x y, outsideAdj edges x y = true → G.Adj x y)
    {start current : Fin r} {length : Nat} (P : G.SimplePath length start current)
    (used : List (Fin r)) (size : used.length = length + 1)
    (cover : ∀ i, P.vertex i ∈ used) (fuel : Nat) :
    ∀ t ∈ exteriorWalks edges start fuel current used,
      0 < t.2.2 ∧ Nonempty (G.SimplePath t.2.2 t.1 t.2.1) := by
  induction fuel generalizing current length used with
  | zero => simp [exteriorWalks]
  | succ fuel ih =>
    intro t ht
    obtain ⟨v, eligible, hrest⟩ := List.mem_flatMap.mp ht
    obtain ⟨_, ok⟩ := List.mem_filter.mp eligible
    obtain ⟨fresh, edge⟩ := Bool.and_eq_true_iff.mp ok
    have absent : v ∉ used := by simpa [List.contains_iff_mem] using fresh
    let Q := P.snoc v (fun i eq => absent (eq ▸ cover i)) (sound _ _ edge)
    have qCover (i : Fin (length + 2)) : Q.vertex i ∈ v :: used := by
      induction i using Fin.lastCases with
      | last => simp [Q, Graph.SimplePath.snoc]
      | cast j => exact List.mem_cons_of_mem _ (by simpa [Q, Graph.SimplePath.snoc] using cover j)
    rcases List.mem_cons.mp hrest with eq | more
    · subst t
      simp only [size, Nat.zero_lt_succ]
      exact ⟨True.intro, ⟨Q⟩⟩
    · exact ih Q (v :: used) (by simp [size, Nat.add_assoc]) qCover t more

private theorem exteriorLimits_sound {G : Graph r} {edges : List (ExteriorEdge r)}
    (sound : ∀ x y, outsideAdj edges x y = true → G.Adj x y)
    (t : Fin r × Fin r × Nat) (ht : t ∈ exteriorLimits edges) :
    0 < t.2.2 ∧ Nonempty (G.SimplePath t.2.2 t.1 t.2.1) := by
  obtain ⟨start, _, mem⟩ := List.mem_flatMap.mp ht
  exact exteriorWalks_sound sound (Graph.SimplePath.single G start) [start]
    (by simp) (by simp [Graph.SimplePath.single]) _ t mem

private theorem adjacencyLimits_sound {G : Graph r} {edges : List (ExteriorEdge r)}
    (sound : ∀ x y, outsideAdj edges x y = true → G.Adj x y)
    (t : Fin r × Fin r × Nat) (ht : t ∈ adjacencyLimits edges) :
    0 < t.2.2 ∧ Nonempty (G.SimplePath t.2.2 t.1 t.2.1) := by
  obtain ⟨⟨x,y⟩, mem, hm⟩ := List.mem_flatMap.mp ht
  have edge : G.Adj x y := sound x y (Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr mem)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨Nat.zero_lt_succ 0, ⟨Graph.SimplePath.one edge⟩⟩
  · exact ⟨Nat.zero_lt_succ 0, ⟨Graph.SimplePath.one (G.symmetric edge)⟩⟩

private theorem upperContacts_sound (L cap : Nat) (rules : List ContactRule) (lower actual : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat))
    (low : ∀ x, lower x ≤ actual x) (high : ∀ x, actual x ≤ cap)
    (paths : ∀ t ∈ limits, 0 < t.2.2 ∧
      PathContactBounds L rules actual t.2.2 t.1 t.2.1) (x : Fin r) :
    actual x ≤ upperContacts L cap rules lower limits x := by
  have fold_bound (bs : List (Fin r × Fin r × Nat)) (start : Nat)
      (init : actual x ≤ start)
      (spec : ∀ t ∈ bs, 0 < t.2.2 ∧ PathContactBounds L rules actual t.2.2 t.1 t.2.1) :
      actual x ≤ upperContacts L start rules lower bs x := by
    induction bs generalizing start with
    | nil => exact init
    | cons u us hu =>
      obtain ⟨positive, localBound, ruleBound⟩ := spec u (by simp)
      let B := if u.1 == x then min start (clampContacts rules u.2.2 (lower u.2.1) ((L + 1 - u.2.2 - lower u.2.1) / 2))
        else if u.2.1 == x then min start (clampContacts rules u.2.2 (lower u.1) (L + 1 - u.2.2 - 2 * lower u.1)) else start
      change actual x ≤ upperContacts L B rules lower us x
      apply hu B _ (fun edge he => spec edge (by simp [he]))
      dsimp [B]
      by_cases h1 : u.1 = x
      · have other := low u.2.1
        rw [h1] at localBound
        simp only [h1, beq_self_eq_true, ite_true]
        refine Nat.le_min.mpr ⟨init,clampContacts_sound rules _ _ _ _ (by omega) ?_⟩
        intro rule mem eq threshold
        simpa only [h1] using (ruleBound rule mem eq).2 (Nat.le_trans threshold other)
      · by_cases h2 : u.2.1 = x
        · have other := low u.1
          rw [h2] at localBound
          simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ite_false, h2,
            beq_self_eq_true, ite_true]
          refine Nat.le_min.mpr ⟨init,clampContacts_sound rules _ _ _ _ (by omega) ?_⟩
          intro rule mem eq threshold
          simpa only [h2] using (ruleBound rule mem eq).1 (Nat.le_trans threshold other)
        · simpa [h1,h2] using init
  exact fold_bound limits cap (high x) paths

private theorem sum_contact_map_le (xs : List α) (a b : α → Nat) (le : ∀ x, a x ≤ b x) :
    (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x tail h => exact Nat.add_le_add (le x) h

private theorem insufficientContacts_sound (L cap need edges : Nat) (rules : List ContactRule) (lower actual : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat))
    (low : ∀ x, lower x ≤ actual x) (high : ∀ x, actual x ≤ cap)
    (paths : ∀ t ∈ limits, 0 < t.2.2 ∧
      PathContactBounds L rules actual t.2.2 t.1 t.2.1)
    (budget : need ≤ edges + ((List.finRange r).map actual).sum)
    (blocked : insufficientContacts L cap need edges rules lower limits = true) : False := by
  have upper := upperContacts_sound L cap rules lower actual limits low high paths
  rcases Bool.or_eq_true_iff.mp blocked with deficient | few
  · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp deficient
    exact (Nat.not_lt_of_ge (Nat.le_trans (low x) (upper x))) (of_decide_eq_true hx)
  · have floor := sum_contact_map_le (List.finRange r) actual (upperContacts L cap rules lower limits) upper
    have ceiling : edges + ((List.finRange r).map (upperContacts L cap rules lower limits)).sum < need :=
      of_decide_eq_true few
    omega

private theorem exteriorBlocked_sound {G : Graph r} (L d cap need : Nat) (rules : List ContactRule) (actual : Fin r → Nat)
    (degree : ∀ x, d ≤ G.degreeIn (List.finRange r) x + actual x)
    (high : ∀ x, actual x ≤ cap)
    (paths : ∀ length a b, 0 < length → G.SimplePath length a b →
      PathContactBounds L rules actual length a b)
    (budget : need ≤ G.edgeCount + ((List.finRange r).map actual).sum)
    (chosen options : List (ExteriorEdge r))
    (model : (chosenExteriorEdges G).Perm (chosen ++ options.filter (fun p => by
      classical exact decide (G.Adj p.1 p.2))))
    (checked : exteriorBlocked L r d cap need rules chosen options = true) :
    ∀ i j, ¬ G.Adj i j := by
  classical
  let possible := chosen ++ options
  let lower := neededContacts possible d
  have known : chosen ⊆ chosenExteriorEdges G := by
    intro e he
    exact (model.mem_iff).mpr (List.mem_append_left _ he)
  have possibleMem : chosenExteriorEdges G ⊆ possible := by
    intro e he
    exact (List.mem_append.mp ((model.mem_iff).mp he)).elim (List.mem_append_left _) (fun h =>
      List.mem_append_right _ (List.mem_filter.mp h).1)
  have fromChosen (i j) (edge : outsideAdj chosen i j = true) : G.Adj i j := by
    apply (outsideAdj_chosen _ _).mp
    rcases Bool.or_eq_true_iff.mp edge with a | b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr (known (List.contains_iff_mem.mp a))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (known (List.contains_iff_mem.mp b))))
  have inPossible (i j) (edge : G.Adj i j) : outsideAdj possible i j = true := by
    rcases Bool.or_eq_true_iff.mp ((outsideAdj_chosen i j).mpr edge) with a | b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr (possibleMem (List.contains_iff_mem.mp a))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (possibleMem (List.contains_iff_mem.mp b))))
  have low (x : Fin r) : lower x ≤ actual x := by
    have h : G.degreeIn (List.finRange r) x ≤ (List.finRange r).countP (outsideAdj possible x) := by
      unfold Graph.degreeIn
      simp only [List.countP_eq_length_filter]
      have nd : ((List.finRange r).filter (fun y => decide (G.Adj x y))).Nodup :=
        (List.nodup_finRange r).filter _
      exact nd.length_le_of_subset (fun y hy =>
        List.mem_filter.mpr ⟨(List.mem_filter.mp hy).1, inPossible _ _ (of_decide_eq_true (List.mem_filter.mp hy).2)⟩)
    have floor := degree x
    unfold lower neededContacts
    omega
  have length : (chosenExteriorEdges G).length = G.edgeCount := by
    unfold Graph.edgeCount
    exact (List.countP_eq_length_filter ..).symm
  have bound : G.edgeCount ≤ possible.length := by
    rw [← length, model.length_eq]
    simp only [possible, List.length_append]
    exact Nat.add_le_add_left (List.length_filter_le _ _) _
  have large : need ≤ possible.length + ((List.finRange r).map actual).sum := by omega
  change (possible.isEmpty || insufficientContacts L cap need possible.length rules lower [] ||
    insufficientContacts L cap need possible.length rules lower (adjacencyLimits chosen) ||
    insufficientContacts L cap need possible.length rules lower (exteriorLimits chosen)) = true at checked
  have excluded (limits) := insufficientContacts_sound L cap need possible.length rules lower actual limits low high
  rcases Bool.or_eq_true_iff.mp checked with h | allPaths
  · rcases Bool.or_eq_true_iff.mp h with h | adjacent
    · rcases Bool.or_eq_true_iff.mp h with empty | first
      · intro i j edge
        have mem := inPossible i j edge
        have nil : possible = [] := List.isEmpty_iff.mp empty
        simp [nil, outsideAdj] at mem
      · exact (excluded [] (by simp) large first).elim
    · exact (excluded _ (fun e he => by
        obtain ⟨positive, ⟨P⟩⟩ := adjacencyLimits_sound fromChosen e he
        exact ⟨positive, paths _ _ _ positive P⟩) large adjacent).elim
  · exact (excluded _ (fun e he => by
      obtain ⟨positive, ⟨P⟩⟩ := exteriorLimits_sound fromChosen e he
      exact ⟨positive, paths _ _ _ positive P⟩) large allPaths).elim

theorem exteriorCheck_sound {G : Graph r} (L d cap need : Nat) (rules : List ContactRule) (actual : Fin r → Nat)
    (degree : ∀ x, d ≤ G.degreeIn (List.finRange r) x + actual x)
    (high : ∀ x, actual x ≤ cap)
    (paths : ∀ length a b, 0 < length → G.SimplePath length a b →
      PathContactBounds L rules actual length a b)
    (budget : need ≤ G.edgeCount + ((List.finRange r).map actual).sum)
    (options : List (Fin r × Fin r)) (covers : (edgePairs r).Perm options)
    (check : exteriorCheck L r d cap need rules options = true) :
    ∀ i j, ¬ G.Adj i j := by
  classical
  let present (e : ExteriorEdge r) := decide (G.Adj e.1 e.2)
  have replay (options chosen : List (ExteriorEdge r))
      (model : (chosenExteriorEdges G).Perm (chosen ++ options.filter present))
      (verified : exteriorSearch L r d cap need rules chosen options = true) :
      ∀ i j, ¬ G.Adj i j := by
    induction options generalizing chosen with
    | nil =>
      exact exteriorBlocked_sound L d cap need rules actual degree high paths budget chosen [] model verified
    | cons e rest ih =>
      rcases Bool.or_eq_true_iff.mp verified with blocked | branches
      · exact exteriorBlocked_sound L d cap need rules actual degree high paths budget chosen (e :: rest) model blocked
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp branches
        cases h : present e
        · exact ih chosen (by simpa [List.filter_cons,h] using model) left
        · exact ih (chosen ++ [e]) (by simpa [List.filter_cons,h,List.append_assoc] using model) right
  exact replay options [] (covers.filter present) check



private def exteriorSites (r word length : Nat) : List (Fin r) :=
  (List.range (length+1)).filterMap fun k =>
    let i := (word >>> (4*k)) % 16
    if h : i<r then some ⟨i,h⟩ else none

private def codedExteriorPath (chosen : List (ExteriorEdge r)) (word : Nat) :
    Option (Fin r × Fin r × Nat) := do
  let length := word >>> 36
  let sites := exteriorSites r word length
  let a ← sites.head?
  let b ← sites.getLast?
  let links := sites.zip sites.tail
  let possible := fun i => (((links.filter fun p => p.1 == i).map Prod.snd).filter
    (outsideAdj chosen i))
  if 0<length ∧ rimRoute possible b length a [a] = true then
    some (a,b,length)
  else none

private theorem codedExteriorPath_sound {G : Graph r} {chosen : List (ExteriorEdge r)}
    (edge : ∀ a b, outsideAdj chosen a b=true → G.Adj a b)
    {word : Nat} {limit : Fin r × Fin r × Nat} (ok : codedExteriorPath chosen word=some limit) :
    0<limit.2.2 ∧ Nonempty (G.SimplePath limit.2.2 limit.1 limit.2.1) := by
  unfold codedExteriorPath at ok
  dsimp only at ok
  cases ha : (exteriorSites r word (word >>> 36)).head? with
  | none => simp [ha] at ok
  | some a =>
    simp only [ha] at ok
    cases hb : (exteriorSites r word (word >>> 36)).getLast? with
    | none => simp [hb] at ok
    | some b =>
      simp only [hb] at ok
      change (if 0 < word >>> 36 ∧ rimRoute _ b (word >>> 36) a [a] = true
        then some (a,b,word >>> 36) else none) = some limit at ok
      split at ok
      · rename_i accepted
        obtain rfl := Option.some.inj ok
        obtain ⟨P,_⟩ := rimRoute_sound id (fun _ _ h => h) _
          (fun i j mem => edge i j (List.mem_filter.mp mem).2) accepted.2
        exact ⟨accepted.1,⟨P⟩⟩
      · contradiction

private def replayExteriorNode (L d cap need : Nat) (rules : List ContactRule)
    (chosen options : List (ExteriorEdge r)) (words : List Nat) : Bool :=
  let possible := chosen++options
  possible.isEmpty || (words.mapM (codedExteriorPath chosen)).any fun bounds =>
    insufficientContacts L cap need possible.length rules (neededContacts possible d) bounds

private theorem replayExteriorNode_sound {G : Graph r} (L d cap need : Nat)
    (rules : List ContactRule) (actual : Fin r → Nat)
    (degree : ∀ x, d≤G.degreeIn (List.finRange r) x+actual x)
    (high : ∀ x, actual x≤cap)
    (paths : ∀ length a b, 0<length → G.SimplePath length a b →
      PathContactBounds L rules actual length a b)
    (budget : need≤G.edgeCount+((List.finRange r).map actual).sum)
    (chosen options : List (ExteriorEdge r))
    (model : (chosenExteriorEdges G).Perm (chosen ++ options.filter (fun p => by
      classical exact decide (G.Adj p.1 p.2))))
    (words : List Nat)
    (accepted : replayExteriorNode L d cap need rules chosen options words=true) :
    ∀ i j, ¬G.Adj i j := by
  classical
  let possible := chosen++options
  have chosenOK (a b : Fin r) (edge : outsideAdj chosen a b=true) : G.Adj a b := by
    apply (outsideAdj_chosen _ _).mp
    have contains (e : ExteriorEdge r) (mem : chosen.contains e=true) :
        (chosenExteriorEdges G).contains e=true :=
      List.contains_iff_mem.mpr ((model.mem_iff).mpr
        (List.mem_append_left _ (List.contains_iff_mem.mp mem)))
    exact (Bool.or_eq_true_iff.mp edge).elim
      (fun h => Bool.or_eq_true_iff.mpr (Or.inl (contains _ h)))
      (fun h => Bool.or_eq_true_iff.mpr (Or.inr (contains _ h)))
  have possibleOK (a b : Fin r) (edge : G.Adj a b) : outsideAdj possible a b=true := by
    have contains (e : ExteriorEdge r) (mem : (chosenExteriorEdges G).contains e=true) :
        possible.contains e=true := List.contains_iff_mem.mpr
      ((List.mem_append.mp ((model.mem_iff).mp (List.contains_iff_mem.mp mem))).elim
        (List.mem_append_left _) (fun h => List.mem_append_right _ (List.mem_filter.mp h).1))
    exact (Bool.or_eq_true_iff.mp ((outsideAdj_chosen a b).mpr edge)).elim
      (fun h => Bool.or_eq_true_iff.mpr (Or.inl (contains _ h)))
      (fun h => Bool.or_eq_true_iff.mpr (Or.inr (contains _ h)))
  rcases Bool.or_eq_true_iff.mp accepted with empty | checked
  · intro a b edge
    have inGraph := possibleOK a b edge
    have nil : possible=[] := List.isEmpty_iff.mp empty
    simp [nil,outsideAdj] at inGraph
  exfalso
  have low (x : Fin r) : neededContacts possible d x≤actual x := by
    have h : G.degreeIn (List.finRange r) x≤(List.finRange r).countP (outsideAdj possible x) := by
      unfold Graph.degreeIn
      simp only [List.countP_eq_length_filter]
      have nd : ((List.finRange r).filter (fun y => decide (G.Adj x y))).Nodup :=
        (List.nodup_finRange r).filter _
      exact nd.length_le_of_subset (fun y hy =>
        List.mem_filter.mpr ⟨(List.mem_filter.mp hy).1, possibleOK _ _
          (of_decide_eq_true (List.mem_filter.mp hy).2)⟩)
    have floor := degree x
    unfold neededContacts
    omega
  have count : (chosenExteriorEdges G).length=G.edgeCount := List.countP_eq_length_filter.symm
  have upper : G.edgeCount≤possible.length := by
    rw [←count,model.length_eq]
    simp only [possible,List.length_append]
    exact Nat.add_le_add_left (List.length_filter_le _ _) _
  have large : need≤possible.length+((List.finRange r).map actual).sum := by omega
  have spec (W : List Nat) (limits : List (Fin r × Fin r × Nat))
      (ok : W.mapM (codedExteriorPath chosen)=some limits) :
      ∀ x∈limits, 0<x.2.2 ∧ PathContactBounds L rules actual x.2.2 x.1 x.2.1 := by
    induction W generalizing limits with
    | nil =>
      have nil : limits=[] := (Option.some.inj ok).symm
      simp [nil]
    | cons w tail ih =>
      simp only [List.mapM_cons] at ok
      cases hw : codedExteriorPath chosen w with
      | none => simp [hw] at ok
      | some t =>
        simp only [hw] at ok
        cases hs : tail.mapM (codedExteriorPath chosen) with
        | none => simp [hs] at ok
        | some ts =>
          simp only [hs] at ok
          have eq : t::ts=limits := Option.some.inj ok
          subst limits
          intro x hx
          rcases List.mem_cons.mp hx with rfl | later
          · obtain ⟨positive,⟨P⟩⟩ := codedExteriorPath_sound chosenOK hw
            exact ⟨positive,paths _ _ _ positive P⟩
          · exact ih ts hs _ later
  cases h : words.mapM (codedExteriorPath chosen) with
  | none =>
    change (words.mapM (codedExteriorPath chosen)).any _=true at checked
    rw [h] at checked
    contradiction
  | some bounds =>
    change (words.mapM (codedExteriorPath chosen)).any _=true at checked
    rw [h] at checked
    exact insufficientContacts_sound L cap need possible.length rules (neededContacts possible d)
      actual bounds low high (spec _ _ h) large checked

private def replayExteriorPlan (L d cap need : Nat) (rules : List ContactRule)
    (chosen : List (ExteriorEdge r)) :
    List (ExteriorEdge r) → List (List Nat) → Option (List (List Nat))
  | _, [] => none
  | options, (_::words)::tail =>
    if replayExteriorNode L d cap need rules chosen options words then some tail else none
  | [], []::_ => none
  | e::options, []::tail => do
    let right ← replayExteriorPlan L d cap need rules chosen options tail
    replayExteriorPlan L d cap need rules (chosen++[e]) options right

/-- Replay an exterior search certificate. A branch splits on one edge.
Each terminal node lists paths that, together with the hereditary cut,
rule out every nonempty exterior graph in that branch. -/
def exteriorPlanCheck (L r d cap need : Nat) (rules : List ContactRule)
    (options : List (Fin r×Fin r)) (plan : List (List Nat)) : Bool :=
  (replayExteriorPlan L d cap need rules [] options plan).isSome

theorem exteriorPlanCheck_sound {G : Graph r} (L d cap need : Nat) (rules : List ContactRule)
    (actual : Fin r → Nat) (degree : ∀ x, d≤G.degreeIn (List.finRange r) x+actual x)
    (high : ∀ x, actual x≤cap)
    (paths : ∀ length a b, 0<length → G.SimplePath length a b →
      PathContactBounds L rules actual length a b)
    (budget : need≤G.edgeCount+((List.finRange r).map actual).sum)
    (options : List (Fin r×Fin r)) (covers : (edgePairs r).Perm options)
    (plan : List (List Nat)) (checked : exteriorPlanCheck L r d cap need rules options plan=true) :
    ∀ i j, ¬G.Adj i j := by
  classical
  let present (e : ExteriorEdge r) := decide (G.Adj e.1 e.2)
  have replay (options chosen : List (ExteriorEdge r)) (p : List (List Nat))
      (model : (chosenExteriorEdges G).Perm (chosen ++ options.filter present))
      (verified : (replayExteriorPlan L d cap need rules chosen options p).isSome=true) :
      ∀ i j, ¬G.Adj i j := by
    induction options generalizing chosen p with
    | nil =>
      rcases p with _ | ⟨_ | ⟨x,words⟩,rest⟩
      · contradiction
      · contradiction
      · apply replayExteriorNode_sound L d cap need rules actual degree high paths budget chosen [] model words
        cases h : replayExteriorNode L d cap need rules chosen [] words
        · simp [replayExteriorPlan,h] at verified
        · rfl
    | cons e options ih =>
      rcases p with _ | ⟨_ | ⟨x,words⟩,rest⟩
      · contradiction
      · cases left : replayExteriorPlan L d cap need rules chosen options rest with
        | none => simp [replayExteriorPlan,left] at verified
        | some right =>
          cases h : present e
          · exact ih chosen rest (by simpa [List.filter_cons,h] using model) (by simp [left])
          · exact ih (chosen++[e]) right
              (by simpa [List.filter_cons,h,List.append_assoc] using model)
              (by simpa [replayExteriorPlan,left] using verified)
      · apply replayExteriorNode_sound L d cap need rules actual degree high paths budget chosen (e::options) model words
        cases h : replayExteriorNode L d cap need rules chosen (e::options) words
        · simp [replayExteriorPlan,h] at verified
        · rfl
  exact replay options [] plan (covers.filter present) checked

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

/-- The forbidden subgraphs and independence bound used in the hereditary argument. -/
structure DensityRestrictions (G : Graph n) : Prop where
  noCycle : ¬ ContainsC11 G
  noIndependentSet : ¬ G.HasIndependentSet 17
  noClique : ¬ G.ContainsClique 8
  noBiclique : ¬ ContainsInducedK55 G

theorem DensityRestrictions.induced {G : Graph n} (h : DensityRestrictions G)
    (f : Fin m → Fin n) (inj : Function.Injective f) : DensityRestrictions (G.induced f) := by
  refine ⟨fun c => h.noCycle (containsC11_of_induced f inj c), ?_, ?_, ?_⟩
  · rintro ⟨labels, hf, independent⟩
    exact h.noIndependentSet ⟨f ∘ labels, inj.comp hf, independent⟩
  · rintro ⟨labels, hf, clique⟩
    exact h.noClique ⟨f ∘ labels, inj.comp hf, clique⟩
  · rintro ⟨labels, hf, across⟩
    exact h.noBiclique ⟨f ∘ labels, inj.comp hf, across⟩

theorem map_finRange_inList (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [inList]

theorem edgeCount_induced_list (G : Graph n) (xs : List (Fin n)) :
    (G.induced (inList xs)).edgeCount = G.edgeCountIn xs := by
  rw [← (G.induced (inList xs)).edgeCountIn_finRange, G.edgeCountIn_induced,
    map_finRange_inList]

theorem degreeIn_eq_zero {G : Graph n} {A : List (Fin n)} {v : Fin n}
    (h : ∀ x ∈ A, ¬ G.Adj v x) : G.degreeIn A v = 0 := by
  classical
  exact List.countP_eq_zero.mpr (fun x hx hx' => h x hx (of_decide_eq_true hx'))

private theorem exists_two_vertex_split (G : Graph n) (large : 4 ≤ n)
    (failure : ¬ G.IsThreeConnected) :
    ∃ A B S : List (Fin n), (A ++ B ++ S).Perm (List.finRange n) ∧
      A ≠ [] ∧ B ≠ [] ∧ S.length ≤ 2 ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  let reaches (u v a b : Fin n) := ∃ (d : Nat) (P : G.SimplePath d a b),
    ∀ i, P.vertex i ≠ u ∧ P.vertex i ≠ v
  have stops : ∃ u v a b, a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ ¬ reaches u v a b := by
    apply Classical.byContradiction
    intro ok
    apply failure
    refine ⟨large, fun u v a b au av bu bv => ?_⟩
    apply Classical.byContradiction
    intro no
    exact ok ⟨u,v,a,b,au,av,bu,bv,no⟩
  obtain ⟨u,v,a,b,au,av,bu,bv,stop⟩ := stops
  let p (x : Fin n) := decide (reaches u v a x)
  let q (x : Fin n) := decide (x ≠ u ∧ x ≠ v)
  let all := List.finRange n
  let A := all.filter p
  let rest := all.filter (fun x => !p x)
  let B := rest.filter q
  let S := rest.filter (fun x => !q x)
  have part : (A ++ B ++ S).Perm all :=
    (List.Perm.of_eq (List.append_assoc A B S)).trans
      (((List.filter_append_perm q rest).append_left A).trans (List.filter_append_perm p all))
  have hA : a ∈ A := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true
    ⟨0,Graph.SimplePath.single G a,fun _ => ⟨au,av⟩⟩⟩
  have hB : b ∈ B :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _, by simp [p,stop]⟩,
      decide_eq_true ⟨bu,bv⟩⟩
  have nd := part.nodup_iff.mpr (List.nodup_finRange n)
  have ndS := (List.nodup_append.mp nd).2.1
  have short : S.length ≤ 2 := by
    have sub : S ⊆ [u,v] := by
      intro x hx
      have h := (List.mem_filter.mp hx).2
      by_cases eu : x = u
      · simp [eu]
      by_cases ev : x = v
      · simp [ev]
      · simp [q,eu,ev] at h
    exact ndS.length_le_of_subset sub
  refine ⟨A,B,S,part,fun empty => by simp [empty] at hA,
    fun empty => by simp [empty] at hB,short,?_⟩
  intro x hx y hy xy
  obtain ⟨d,P,within⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  have notReached : ¬ reaches u v a y := by
    have h := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
    simpa [p] using h
  have fresh : y ≠ u ∧ y ≠ v := of_decide_eq_true (List.mem_filter.mp hy).2
  apply notReached
  by_cases contained : ∃ i, P.vertex i = y
  · obtain ⟨i,hit⟩ := contained
    let start : Fin (d+1) := ⟨0,by omega⟩
    have origin : P.vertex start = a := P.first
    have shortened :
        ∃ (length : Nat) (Q : G.SimplePath length (P.vertex start) (P.vertex i)),
          ∀ j, Q.vertex j ≠ u ∧ Q.vertex j ≠ v := by
      refine ⟨i.val - start.val,P.segment start i (by change 0 ≤ i.val; omega),?_⟩
      intro j
      exact within ⟨start.val+j.val,by have := j.isLt; have := i.isLt; omega⟩
    rw [origin,hit] at shortened
    exact shortened
  · refine ⟨d+1,P.snoc y (fun i eq => contained ⟨i,eq⟩) xy,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa [Graph.SimplePath.snoc] using fresh
    | cast i => simpa [Graph.SimplePath.snoc] using within i

private theorem separator_edge_budget : ∀ (n : Fin 42) (a : Fin 22) (b : Fin 42),
    21 ≤ n.val → 10 ≤ a.val → a.val ≤ b.val → b.val < n.val →
    n.val ≤ a.val+b.val → a.val+b.val ≤ n.val+2 →
    cycleFreeEdgeBound a.val +
      (if 20 ≤ b.val then densityBound b.val else cycleFreeEdgeBound b.val) ≤
      densityBound n.val := by decide +kernel

/-- Minimality bounds the larger side of a separator, and the small-graph
extremal bound controls the smaller side. -/
private theorem three_connected_of_minimal_density {G : Graph n}
    (large : 21 ≤ n) (small : n ≤ 41) (avoid : ¬ ContainsC11 G)
    (dense : densityBound n < G.edgeCount)
    (degree : ∀ x, 9 ≤ G.degreeIn (List.finRange n) x)
    (minimal : ∀ (m : Nat) (f : Fin m → Fin n), 20 ≤ m → m < n →
      Function.Injective f → (G.induced f).edgeCount ≤ densityBound m) :
    G.IsThreeConnected := by
  classical
  apply Classical.byContradiction
  intro failure
  obtain ⟨A,B,S,part,an,bn,s2,noCross⟩ := exists_two_vertex_split G (by omega) failure
  have contradict (L R : List (Fin n)) (part : (L ++ R ++ S).Perm (List.finRange n))
      (nonL : L ≠ []) (nonR : R ≠ []) (sorted : L.length ≤ R.length)
      (off : ∀ a ∈ L, ∀ b ∈ R, ¬ G.Adj a b) : False := by
    have nd := part.nodup_iff.mpr (List.nodup_finRange n)
    obtain ⟨ndLR,ndS,disj⟩ := List.nodup_append.mp nd
    obtain ⟨ndL,ndR,_⟩ := List.nodup_append.mp ndLR
    let X := L ++ S
    let Y := R ++ S
    have ndX : X.Nodup := List.nodup_append.mpr ⟨ndL,ndS,fun a ha b hb => disj _ (List.mem_append_left _ ha) _ hb⟩
    have ndY : Y.Nodup := List.nodup_append.mpr ⟨ndR,ndS,fun a ha b hb => disj _ (List.mem_append_right _ ha) _ hb⟩
    have len := part.length_eq
    simp only [List.length_append,List.length_finRange] at len
    have xlen : X.length = L.length+S.length := List.length_append
    have ylen : Y.length = R.length+S.length := List.length_append
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil L nonL
    have da := degree a
    have compare : G.degreeIn (L ++ R ++ S) a = G.degreeIn (List.finRange n) a :=
      part.countP_eq (fun x => decide (G.Adj a x))
    rw [G.degreeIn_append,G.degreeIn_append,degreeIn_eq_zero (off a ha),Nat.add_zero,
      ← G.degreeIn_append] at compare
    have limit := G.degreeIn_le_pred_length (xs := X) (List.mem_append_left _ ha)
    change G.degreeIn X a = G.degreeIn (List.finRange n) a at compare
    have xlo : 10 ≤ X.length := by omega
    have xhi : X.length < 22 := by omega
    have yhi : Y.length < n := by have := List.length_pos_of_mem ha; omega
    have yz : Y.length < 42 := by omega
    have noCycle (Z : List (Fin n)) (ndZ : Z.Nodup) : ¬ ContainsC11 (G.induced (inList Z)) :=
      fun h => avoid (containsC11_of_induced _ (inList_injective Z ndZ) h)
    have costX : G.edgeCountIn X ≤ cycleFreeEdgeBound X.length := by
      rw [← edgeCount_induced_list G X]
      exact edgeCount_le_cycleFreeEdgeBound (by omega) (noCycle X ndX)
    have costY : G.edgeCountIn Y ≤
        (if 20 ≤ Y.length then densityBound Y.length else cycleFreeEdgeBound Y.length) := by
      rw [← edgeCount_induced_list G Y]
      split
      · exact minimal Y.length (inList Y) (by assumption) yhi (inList_injective Y ndY)
      · exact edgeCount_le_cycleFreeEdgeBound (by omega) (noCycle Y ndY)
    have absent : (L.map (G.degreeIn R)).sum = 0 := by
      have eq : L.map (G.degreeIn R) = L.map (fun _ => (0 : Nat)) :=
        List.map_congr_left (fun x hx => degreeIn_eq_zero (off x hx))
      rw [eq]
      change (L.map (Function.const (Fin n) 0)).sum = 0
      rw [List.map_const,List.sum_replicate_nat,Nat.mul_zero]
    have total := G.edgeCountIn_perm part
    rw [G.edgeCountIn_finRange,G.edgeCountIn_append (L ++ R) S,G.edgeCountIn_append L R,
      absent,Nat.add_zero,List.map_append,List.sum_append] at total
    have left := G.edgeCountIn_append L S
    have right := G.edgeCountIn_append R S
    change G.edgeCountIn X = _ at left
    change G.edgeCountIn Y = _ at right
    have bound := separator_edge_budget ⟨n,by omega⟩ ⟨X.length,xhi⟩ ⟨Y.length,yz⟩
    change 21 ≤ n → 10 ≤ X.length → X.length ≤ Y.length → Y.length < n →
      n ≤ X.length+Y.length → X.length+Y.length ≤ n+2 → _ at bound
    have cap := bound large xlo (by omega) yhi (by omega) (by omega)
    change cycleFreeEdgeBound X.length +
      (if 20 ≤ Y.length then densityBound Y.length else cycleFreeEdgeBound Y.length) ≤
      densityBound n at cap
    omega
  rcases Nat.le_total A.length B.length with h | h
  · exact contradict A B part an bn h noCross
  · exact contradict B A ((List.Perm.append_right S List.perm_append_comm).trans part) bn an h
      (fun b hb a ha edge => noCross a ha b hb (G.symmetric edge))

/-- A least-order violation of the hereditary density bound. -/
structure MinimalDensityCounterexample (G : Graph n) : Prop where
  orderLower : 20 ≤ n
  orderUpper : n ≤ 41
  restrictions : DensityRestrictions G
  dense : densityBound n < G.edgeCount
  smaller : ∀ (m : Nat) (H : Graph m), 20 ≤ m → m < n →
    DensityRestrictions H → H.edgeCount ≤ densityBound m

theorem exists_minimal_density_counterexample {G : Graph n} (lo : 20 ≤ n) (hi : n ≤ 41)
    (restrictions : DensityRestrictions G) (dense : densityBound n < G.edgeCount) :
    ∃ m, m ≤ n ∧ ∃ H : Graph m, MinimalDensityCounterexample H := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ m, ∃ H : Graph m, 20 ≤ m ∧ m < n ∧
        DensityRestrictions H ∧ densityBound m < H.edgeCount
    · obtain ⟨m,H,hm,less,restricted,high⟩ := small
      obtain ⟨k,upper,J,minimal⟩ := ih m less hm (by omega) restricted high
      exact ⟨k,by omega,J,minimal⟩
    · refine ⟨n,Nat.le_refl _,G,lo,hi,restrictions,dense,?_⟩
      intro m H hm less restricted
      exact Nat.le_of_not_gt (fun high => small ⟨m,H,hm,less,restricted,high⟩)

theorem MinimalDensityCounterexample.not_bipartite {G : Graph n}
    (h : MinimalDensityCounterexample G) : ¬ G.Bipartite := by
  intro bip
  have cap := edgeCount_le_densityBound_of_bipartite h.orderLower
    h.restrictions.noIndependentSet h.restrictions.noBiclique bip
  exact Nat.not_lt_of_ge cap h.dense

theorem MinimalDensityCounterexample.induced_bound {G : Graph n}
    (h : MinimalDensityCounterexample G) (f : Fin m → Fin n) (inj : Function.Injective f)
    (lo : 20 ≤ m) (hi : m < n) : (G.induced f).edgeCount ≤ densityBound m :=
  h.smaller m (G.induced f) lo hi (h.restrictions.induced f inj)

/-- Deleting a nonempty set with at least twenty survivors costs at least
the difference of the density bounds, plus one edge. -/
theorem MinimalDensityCounterexample.edge_loss {G : Graph n} (h : MinimalDensityCounterexample G)
    (xs : List (Fin n)) (nd : xs.Nodup) (lo : 20 ≤ xs.length) (hi : xs.length < n) :
    G.edgeCountIn xs + densityBound n + 1 ≤ G.edgeCount + densityBound xs.length := by
  have cap := h.induced_bound (inList xs) (inList_injective xs nd) lo hi
  rw [edgeCount_induced_list] at cap
  have dense := h.dense
  omega

/-- The minimum degree dictated by the three slopes of the density bound. -/
def densityMinDegree (n : Nat) : Nat :=
  if n ≤ 30 then 10 else if n ≤ 32 then 11 else 9

theorem MinimalDensityCounterexample.degree_lower {G : Graph n} (h : MinimalDensityCounterexample G)
    (lo : 21 ≤ n) (v : Fin n) : densityMinDegree n ≤ G.degreeIn (List.finRange n) v := by
  let xs := (List.finRange n).erase v
  have len : xs.length = n - 1 := by simp [xs, List.mem_finRange]
  have loss := h.edge_loss xs ((List.nodup_finRange n).erase v) (by omega) (by omega)
  rw [len] at loss
  have split := G.edgeCountIn_erase (List.mem_finRange v)
  rw [G.edgeCountIn_finRange] at split
  change G.edgeCount = G.edgeCountIn xs + G.degreeIn (List.finRange n) v at split
  have table : ∀ k : Fin 42, 21 ≤ k.val →
      densityBound (k.val-1) + densityMinDegree k.val = densityBound k.val + 1 := by decide
  have difference := table ⟨n,by have := h.orderUpper; omega⟩ lo
  change densityBound (n-1) + densityMinDegree n = densityBound n + 1 at difference
  omega

theorem MinimalDensityCounterexample.three_connected {G : Graph n}
    (h : MinimalDensityCounterexample G) (lo : 21 ≤ n) : G.IsThreeConnected :=
  three_connected_of_minimal_density lo h.orderUpper h.restrictions.noCycle h.dense
    (fun v => by
      have hd := h.degree_lower lo v
      unfold densityMinDegree at hd
      split at hd
      · omega
      · split at hd <;> omega)
    (fun _ f l r inj => h.induced_bound f inj l r)

theorem MinimalDensityCounterexample.circumference_lower {G : Graph n}
    (h : MinimalDensityCounterexample G) (lo : 21 ≤ n) :
    G.HasCycleAtLeast (2 * densityMinDegree n) := by
  have degree := h.degree_lower lo
  have table : ∀ k : Fin 42, 21≤k.val →
      11≤2*densityMinDegree k.val ∧ 2*densityMinDegree k.val≤k.val := by decide
  obtain ⟨long,order⟩ := table ⟨n,by have := h.orderUpper; omega⟩ lo
  change 11≤2*densityMinDegree n at long
  change 2*densityMinDegree n≤n at order
  exact G.circumference_ge_of_min_degree (h.three_connected lo).isTwoConnected
    (by omega) order (fun v => Nat.mul_le_mul_left 2 (degree v))

def compatibleRimContacts (a b : Fin m) : Bool :=
  !(cycleStep a 1 == b || cycleStep b 1 == a ||
    cycleStep a 9 == b || cycleStep b 9 == a)

theorem contacts_compatible {G : Graph n} (cycle : Fin m → Fin n)
    (large : 12 ≤ m) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ ContainsC11 G)
    {v : Fin n} (outside : ∀ i, v ≠ cycle i) {a b : Fin m}
    (av : G.Adj v (cycle a)) (bv : G.Adj v (cycle b)) :
    compatibleRimContacts a b = true := by
  have noConsecutive (i : Fin m) (first : G.Adj v (cycle i)) :
      ¬ G.Adj v (cycle (cycleStep i 1)) := by
    intro other
    have different : i ≠ cycleStep i 1 := by
      intro eq
      have h : cycleStep i (⟨0,by omega⟩ : Fin m).val =
          cycleStep i (⟨1,by omega⟩ : Fin m).val :=
        (Fin.ext (Nat.mod_eq_of_lt i.isLt)).trans eq
      have := congrArg Fin.val (cycleRotation_injective i h)
      contradiction
    obtain ⟨ear, fresh⟩ := G.attach_exterior_path cycle inj different
      (Graph.SimplePath.single G v) (fun _ => outside) (G.symmetric first) other
    have h := G.longestCycle_ear_bound cycle inj rim longest i 1 (by decide)
      (by omega) (by decide : 0 < 0+2) ear fresh
    omega
  have noNine (i : Fin m) (first : G.Adj v (cycle i)) :
      ¬ G.Adj v (cycle (cycleStep i 9)) := by
    intro other
    let along := G.path_along_cycle cycle inj rim i (l := 9) (by omega)
    let P := along.snoc v (fun k => (outside (cycleStep i k.val)).symm) (G.symmetric other)
    exact avoid ⟨P.vertex,P.injective,G.cycle_embedding_of_closed_path P first⟩
  have one : cycleStep a 1 ≠ b := fun eq => noConsecutive a av (eq.symm ▸ bv)
  have two : cycleStep b 1 ≠ a := fun eq => noConsecutive b bv (eq.symm ▸ av)
  have three : cycleStep a 9 ≠ b := fun eq => noNine a av (eq.symm ▸ bv)
  have four : cycleStep b 9 ≠ a := fun eq => noNine b bv (eq.symm ▸ av)
  simp [compatibleRimContacts,one,two,three,four]

private theorem small_rim_mixed_contact_cap {m : Nat} (order : m=12 ∨ m=14)
    (a b : Fin m) (mixed : a.val%2 ≠ b.val%2) :
    ((List.finRange m).filter fun i => compatibleRimContacts a i && compatibleRimContacts b i).length ≤ m-8 := by
  have twelve : ∀ a b : Fin 12, a.val%2 ≠ b.val%2 →
      ((List.finRange 12).filter fun i => compatibleRimContacts a i && compatibleRimContacts b i).length ≤ 4 :=
    by decide +kernel
  have fourteen : ∀ a b : Fin 14, a.val%2 ≠ b.val%2 →
      ((List.finRange 14).filter fun i => compatibleRimContacts a i && compatibleRimContacts b i).length ≤ 6 :=
    by decide +kernel
  rcases order with rfl | rfl
  · exact twelve a b mixed
  · exact fourteen a b mixed

private theorem dense_contacts_same_parity {G : Graph n} (cycle : Fin m → Fin n)
    (order : m=12 ∨ m=14) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ ContainsC11 G)
    {v : Fin n} (outside : ∀ i, v ≠ cycle i)
    (contacts : m-8 < G.neighbourCountOn cycle v) :
    ∃ i : Fin m, G.Adj v (cycle i) ∧
      ∀ j, G.Adj v (cycle j) → i.val%2 = j.val%2 := by
  classical
  let A := (List.finRange m).filter (G.neighbourProfile cycle v)
  have len : A.length = G.neighbourCountOn cycle v := List.countP_eq_length_filter.symm
  have contact (i : Fin m) : i ∈ A ↔ G.Adj v (cycle i) := by simp [A,Graph.neighbourProfile]
  have nonempty : A ≠ [] := fun eq => by
    rw [eq,List.length_nil] at len
    omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A nonempty
  refine ⟨a,(contact a).mp ha,fun b hb => ?_⟩
  by_cases same : a.val%2=b.val%2
  · exact same
  exfalso
  have small := small_rim_mixed_contact_cap order a b same
  have A_nd : A.Nodup := (List.nodup_finRange _).filter _
  have subset : A ⊆ (List.finRange m).filter
      (fun i => compatibleRimContacts a i && compatibleRimContacts b i) := by
    intro i hi
    have proof {i j : Fin m} := contacts_compatible cycle (by omega) inj rim longest avoid outside (a:=i) (b:=j)
    exact List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
      ⟨proof ((contact a).mp ha) ((contact i).mp hi),proof hb ((contact i).mp hi)⟩⟩
  have := A_nd.length_le_of_subset subset
  omega

theorem alternating_cycle_colours {m : Nat} (pos : 0<m) (side : Fin m → Bool)
    (opposite : ∀ i, side i ≠ side (cycleStep i 1)) :
    m%2=0 ∧ ∀ i j, side i=side j ↔ i.val%2=j.val%2 := by
  let first : Fin m := ⟨0,pos⟩
  have colours (k : Nat) (hk : k<m) :
      side ⟨k,hk⟩ = if k%2=0 then side first else !(side first) := by
    induction k with
    | zero => simp [first]
    | succ k ih =>
      let i : Fin m := ⟨k,by omega⟩
      have step : cycleStep i 1 = ⟨k+1,hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      have next := opposite i
      rw [step] at next
      have prev := ih i.isLt
      change side i = _ at prev
      rw [prev] at next
      by_cases even : k%2=0
      · have oddNext : (k+1)%2≠0 := by omega
        simp only [ite_eq_left even] at next
        rw [ite_eq_right oddNext]
        cases h : side first <;> cases h' : side ⟨k+1,hk⟩ <;> simp_all
      · have evenNext : (k+1)%2=0 := by omega
        simp only [ite_eq_right even] at next
        rw [ite_eq_left evenNext]
        cases h : side first <;> cases h' : side ⟨k+1,hk⟩ <;> simp_all
  constructor
  · by_cases even : m%2=0
    · exact even
    exfalso
    let last : Fin m := ⟨m-1,by omega⟩
    have wrap : cycleStep last 1 = first := by
      apply Fin.ext
      change ((m-1)+1)%m = 0
      rw [show (m-1)+1=m by omega,Nat.mod_self]
    have equal := colours (m-1) last.isLt
    change side last = _ at equal
    rw [ite_eq_left (by omega : (m-1)%2=0)] at equal
    exact opposite last (wrap.symm ▸ equal)
  · intro i j
    rw [colours i.val i.isLt, colours j.val j.isLt]
    by_cases pi : i.val%2=0 <;> by_cases pj : j.val%2=0 <;>
      cases base : side first <;> simp [pi,pj] <;> omega


private theorem degree_le_contacts_plus_exterior {G : Graph n} (cycle : Fin m → Fin n)
    (inj : Function.Injective cycle) (L : List (Fin n)) (nd : L.Nodup)
    (covers : ∀ i, cycle i ∈ L) {v : Fin n} (inside : v ∈ L)
    (outside : ∀ i, v ≠ cycle i) :
    G.degreeIn L v ≤ G.neighbourCountOn cycle v + (L.length-m-1) := by
  classical
  let vertices := (List.finRange m).map cycle
  let rest := L.filter (fun x => !vertices.contains x)
  have sub : vertices ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact covers i
  have ndV : vertices.Nodup := (List.nodup_finRange _).map cycle (fun _ _ ne eq => ne (inj eq))
  have ndR : rest.Nodup := nd.filter _
  have off (x : Fin n) : x ∈ rest ↔ x ∈ L ∧ x ∉ vertices := by simp [rest]
  have part : (vertices ++ rest).Perm L := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨ndV,ndR,?_⟩) nd).mpr
    · intro x
      rw [List.mem_append,off]
      constructor
      · exact fun h => h.elim (fun hx => sub hx) And.left
      · intro mem
        by_cases h : x ∈ vertices
        · exact Or.inl h
        · exact Or.inr ⟨mem,h⟩
    · intro a ha b hb eq
      exact ((off b).mp hb).2 (eq ▸ ha)
  have lv : vertices.length=m := by simp [vertices]
  have lr := part.length_eq
  rw [List.length_append,lv] at lr
  have inRest : v∈rest := (off v).mpr ⟨inside,fun h => by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact outside i eq.symm⟩
  have bound := G.degreeIn_le_pred_length inRest
  have eq : G.degreeIn (vertices++rest) v = G.degreeIn L v := part.countP_eq _
  rw [G.degreeIn_append,G.cycle_degree_eq_contacts] at eq
  omega

private theorem bipartite_of_base_reattachment {G : Graph n} (hi : n≤15)
    (dense : baseLongCycleFloor n≤G.edgeCount) (avoid : ¬ ContainsC11 G)
    (cycle : Fin m → Fin n) (big : 12≤m) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1))
    (v : Fin n) (fresh : ∀ i, v≠cycle i)
    (low : (n-1) / 2 ≥ G.degreeIn (List.finRange n) v)
    (side : Fin n → Bool)
    (across : ∀ x y, x≠v → y≠v → G.Adj x y → side x≠side y)
    (capOn : ∀ L : List (Fin n), L.Nodup → (∀ x∈L, x≠v) →
      12≤L.length → G.edgeCountIn L ≤ baseBipartiteCap L.length) : G.Bipartite := by
  classical
  let R := (List.finRange n).erase v
  have nd : R.Nodup := (List.nodup_finRange n).erase v
  have len : R.length=n-1 := by simp [R,List.mem_finRange]
  have memR (x : Fin n) : x∈R ↔ x≠v := by
    simp [R,(List.nodup_finRange n).mem_erase_iff]
  have covers (i : Fin m) : cycle i∈R := (memR _).mpr (fresh i).symm
  let labels := (List.finRange m).map cycle
  have ndL : labels.Nodup := (List.nodup_finRange m).map cycle (fun _ _ ne eq => ne (inj eq))
  have lsize : labels.length=m := by simp [labels]
  have labelsInside : labels⊆R := fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact covers i
  have size := ndL.length_le_of_subset labelsInside
  rw [lsize] at size
  obtain ⟨even,parity⟩ := alternating_cycle_colours (by omega) (side ∘ cycle) (fun i =>
    across _ _ (fresh i).symm (fresh _).symm (rim i))
  have short : m=12 ∨ m=14 := by omega
  have topDegree := capOn R nd (fun x hx => (memR x).mp hx) (by omega)
  have split := G.edgeCountIn_erase (List.mem_finRange v)
  rw [G.edgeCountIn_finRange] at split
  change G.edgeCount = G.edgeCountIn R + G.degreeIn (List.finRange n) v at split
  rw [len] at topDegree
  have degrees : ∀ k : Fin 16, 13≤k.val →
    baseBipartiteCap (k.val-1)+(k.val-8) ≤ baseLongCycleFloor k.val := by decide
  have degree := degrees ⟨n,by omega⟩ (by change 13≤n; omega)
  change baseBipartiteCap (n-1)+(n-8)≤baseLongCycleFloor n at degree
  have vcontact := degree_le_contacts_plus_exterior (G:=G) cycle inj _ (List.nodup_finRange n)
    (fun i => List.mem_finRange (cycle i)) (List.mem_finRange v) fresh
  rw [List.length_finRange] at vcontact
  have highV : m-7≤G.neighbourCountOn cycle v := by omega
  obtain ⟨a,va,pure⟩ := dense_contacts_same_parity cycle short inj rim longest avoid fresh (by omega)
  have boundR : baseLongCycleFloor (n-1) ≤ G.edgeCountIn R := by
    have table : ∀ k : Fin 16, 13≤k.val →
        baseLongCycleFloor (k.val-1)+(k.val-1)/2 ≤ baseLongCycleFloor k.val := by decide
    have arithmetic := table ⟨n,by omega⟩ (by change 13≤n; omega)
    change baseLongCycleFloor (n-1)+(n-1)/2 ≤ baseLongCycleFloor n at arithmetic
    omega
  have neighbours (x : Fin n) (vx : G.Adj v x) : side x = side (cycle a) := by
    by_cases lies : ∃ i, x=cycle i
    · obtain ⟨i,rfl⟩ := lies
      exact (parity i a).mpr (pure i vx).symm
    have outsideX (i : Fin m) : x≠cycle i := fun eq => lies ⟨i,eq⟩
    have insideR : x∈R := (memR _).mpr (fun same => G.loopless v (same ▸ vx))
    have beyond : ¬ x∈labels := by
      intro hx
      obtain ⟨i,_,eq⟩ := List.mem_map.mp hx
      exact outsideX i eq.symm
    have extra : m+1≤R.length := by
      have nd' : (x::labels).Nodup := List.nodup_cons.mpr ⟨beyond,ndL⟩
      have sub : (x::labels)⊆R := fun _ h => (List.mem_cons.mp h).elim
        (fun h => h.symm ▸ insideR) (fun h => labelsInside h)
      have h := nd'.length_le_of_subset sub
      rw [List.length_cons,lsize] at h
      exact h
    have twelve : m=12 := by omega
    let L := R.erase x
    have shorter : L.length=n-2 := by rw [List.length_erase_of_mem insideR,len]; omega
    have cap := capOn L (nd.erase _) (fun y hy => (memR y).mp (List.mem_of_mem_erase hy)) (by omega)
    rw [shorter] at cap
    have lose := G.edgeCountIn_erase insideR
    change G.edgeCountIn R = G.edgeCountIn L + G.degreeIn R x at lose
    have degrees : ∀ k : Fin 16, 14≤k.val →
      baseBipartiteCap (k.val-2)+(k.val-9) ≤ baseLongCycleFloor (k.val-1) := by decide
    have degree := degrees ⟨n,by omega⟩ (by change 14≤n; omega)
    change baseBipartiteCap (n-2)+(n-9)≤baseLongCycleFloor (n-1) at degree
    have xcontact := degree_le_contacts_plus_exterior (G:=G) cycle inj R nd covers insideR outsideX
    have highX : 5≤G.neighbourCountOn cycle x := by omega
    have clash := G.adjacent_exterior_contacts_bound cycle (by omega) inj rim longest v x fresh outsideX vx
    omega
  let paint (x : Fin n) := if x=v then !(side (cycle a)) else side x
  have atV (x : Fin n) (adj : G.Adj v x) : paint v ≠ paint x := by
    have ne : x≠v := fun h => G.loopless v (h ▸ adj)
    simp only [paint,ite_eq_left rfl,ite_eq_right ne,neighbours x adj]
    cases side (cycle a) <;> decide
  refine ⟨paint, fun x y xy => ?_⟩
  by_cases xv : x=v
  · subst x
    exact atV y xy
  by_cases yv : y=v
  · subst y
    exact Ne.symm (atV x (G.symmetric xy))
  simpa only [paint,ite_eq_right xv,ite_eq_right yv] using across x y xv yv xy

private theorem bipartite_of_long_cycle_at_base_floor {G : Graph n} (hi : n≤20)
    (dense : baseLongCycleFloor n≤G.edgeCount) (long : G.HasCycleAtLeast 11)
    (restricted : DensityRestrictions G) : G.Bipartite := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let admissible (m : Nat) := 11≤m ∧ ∃ cycle : Fin m → Fin n,
      Function.Injective cycle ∧ ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨m,⟨large,cycle,inj,rim⟩,maximal⟩ := exists_maximal_nat_of_bound admissible n long (by
      rintro _ ⟨_,labels,injective,_⟩
      exact VertexSubset.order_le ⟨_,labels,injective⟩)
    have m12 : 12≤m := by
      by_cases equal : m=11
      · subst m
        exact False.elim (restricted.noCycle ⟨cycle,inj,rim⟩)
      · omega
    have mCap : m≤n := VertexSubset.order_le ⟨m,cycle,inj⟩
    by_cases span : m=n
    · subst m
      exact bipartite_of_hamiltonian_at_base_floor G m12 hi dense cycle inj rim restricted.noCycle
    have longest : ¬ G.HasCycleAtLeast (m+1) := by
      rintro ⟨k,large,labels,injective,rim⟩
      have h := maximal k (show admissible k from ⟨by omega,labels,injective,rim⟩)
      omega
    obtain ⟨v,fresh,low⟩ := G.exists_low_degree_outside_longest_cycle cycle (by omega) inj rim longest (by omega)
    let R := (List.finRange n).erase v
    let f := inList R
    let H := G.induced f
    have nd : R.Nodup := (List.nodup_finRange n).erase v
    have len : R.length=n-1 := by simp [R,List.mem_finRange]
    have off (x : Fin n) : x∈R ↔ x≠v := by simp [R,(List.nodup_finRange n).mem_erase_iff]
    have injective : Function.Injective f := inList_injective R nd
    have count : H.edgeCount=G.edgeCountIn R := edgeCount_induced_list G R
    have split := G.edgeCountIn_erase (List.mem_finRange v)
    rw [G.edgeCountIn_finRange] at split
    change G.edgeCount = G.edgeCountIn R + G.degreeIn (List.finRange n) v at split
    have floors : ∀ k : Fin 21, 13≤k.val →
        baseLongCycleFloor (k.val-1)+(k.val-1)/2 ≤ baseLongCycleFloor k.val := by decide
    have step := floors ⟨n,by omega⟩ (by change 13≤n; omega)
    change baseLongCycleFloor (n-1)+(n-1)/2 ≤ baseLongCycleFloor n at step
    have hdense : baseLongCycleFloor R.length≤H.edgeCount := by rw [count,len]; omega
    have hR : DensityRestrictions H := restricted.induced f injective
    have onto (x : Fin n) (ne : x≠v) : ∃ i, f i=x := exists_inList_of_mem ((off x).mpr ne)
    have survives : H.HasCycleAtLeast 11 := by
      have same (i : Fin m) := onto (cycle i) (fresh i).symm
      let pick (i : Fin m) := Classical.choose (same i)
      have eq (i : Fin m) : f (pick i)=cycle i := Classical.choose_spec (same i)
      refine ⟨m,large,pick,fun i j h => inj ((eq i).symm.trans ((congrArg f h).trans (eq j))),?_⟩
      intro i
      change G.Adj (f (pick i)) (f (pick (cycleStep i 1)))
      rw [eq,eq]
      exact rim i
    have bp := ih R.length (by omega) (G:=H) (by omega) hdense survives hR
    by_cases small : n≤15
    · obtain ⟨part,proper⟩ := bp
      let side (x : Fin n) : Bool := decide (∃ (i : Fin R.length), f i=x ∧ part i=true)
      have equal (i : Fin R.length) : side (f i)=part i := by
        cases value : part i
        · apply decide_eq_false
          rintro ⟨j,eq,yes⟩
          exact Bool.false_ne_true (value.symm.trans ((injective eq) ▸ yes))
        · exact decide_eq_true ⟨i,rfl,value⟩
      have across (x y : Fin n) (xv : x≠v) (yv : y≠v) (xy : G.Adj x y) :
          side x≠side y := by
        obtain ⟨i,rfl⟩ := onto x xv
        obtain ⟨j,rfl⟩ := onto y yv
        rw [equal,equal]
        exact proper i j xy
      apply bipartite_of_base_reattachment small dense restricted.noCycle cycle m12 inj rim
        longest v fresh low side across
      intro L ndL offL largeL
      let labels := inList L
      have iL : Function.Injective labels := inList_injective L ndL
      have maximum := ndL.length_le_of_subset (show L⊆List.finRange n from fun x _ => List.mem_finRange x)
      rw [List.length_finRange] at maximum
      have res := restricted.induced labels iL
      have bipL : (G.induced labels).Bipartite :=
        ⟨side ∘ labels,fun x y xy => across _ _ (offL _ (inList_mem L x)) (offL _ (inList_mem L y)) xy⟩
      rw [← edgeCount_induced_list]
      exact edgeCount_le_baseBipartiteCap largeL (by omega) res.noIndependentSet res.noBiclique bipL
    have cap := edgeCount_le_baseBipartiteCap (G:=H) (by omega) (by omega)
      hR.noIndependentSet hR.noBiclique bp
    have smaller : 15≤R.length := by omega
    have eq : baseBipartiteCap R.length=baseLongCycleFloor R.length-1 := by
      simp [baseBipartiteCap,show R.length≠12 by omega,show R.length≠13 by omega,show R.length≠14 by omega]
    rw [eq] at cap
    have positive : 0<baseLongCycleFloor R.length := by unfold baseLongCycleFloor; omega
    omega

/-- The hereditary bound starts at twenty vertices. The short-cycle case
uses the block budget and the long-cycle case uses the checked rim cases. -/
theorem density_bound_at_twenty {G : Graph 20} (restricted : DensityRestrictions G) :
    G.edgeCount≤densityBound 20 := by
  by_cases long : G.HasCycleAtLeast 11
  · apply Nat.le_of_not_gt
    intro dense
    change 91<G.edgeCount at dense
    have bip := bipartite_of_long_cycle_at_base_floor (G:=G) (by decide) (by
      change 92≤G.edgeCount
      omega) long restricted
    exact Nat.not_lt_of_ge (edgeCount_le_densityBound_of_bipartite (by decide)
      restricted.noIndependentSet restricted.noBiclique bip) dense
  · exact edgeCount_le_91_of_no_long_cycle long

theorem MinimalDensityCounterexample.order_gt_twenty {G : Graph n}
    (h : MinimalDensityCounterexample G) : 21≤n := by
  have lo := h.orderLower
  by_cases atBase : n=20
  · subst n
    exact False.elim (Nat.not_lt_of_ge (density_bound_at_twenty h.restrictions) h.dense)
  · omega

/-- A contact set meeting half a longest cycle is a parity class. -/
private theorem half_rim_contacts_same_parity {G : Graph n} (cycle : Fin m → Fin n)
    (large : 12≤m) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ ContainsC11 G)
    {v : Fin n} (fresh : ∀ i, v≠cycle i) (half : m≤2*G.neighbourCountOn cycle v)
    {a b : Fin m} (va : G.Adj v (cycle a)) (vb : G.Adj v (cycle b)) :
    a.val%2=b.val%2 := by
  classical
  let bit := G.neighbourProfile cycle v
  let A := (List.finRange m).filter bit
  let next (i : Fin m) := cycleStep i 1
  let shifted := A.map next
  have mem (i : Fin m) : i∈A ↔ G.Adj v (cycle i) := by simp [A,bit,Graph.neighbourProfile]
  have nextInj : Function.Injective next := by
    let first : Fin m := ⟨1,by omega⟩
    have eq (i : Fin m) : next i = cycleStep first i.val :=
      Fin.ext (by change (i.val+1)%m=(1+i.val)%m; rw [Nat.add_comm])
    intro i j same
    exact cycleRotation_injective first ((eq i).symm.trans (same.trans (eq j)))
  have nonconsecutive (i : Fin m) (hi : i∈A) : next i∉A := by
    intro hj
    have h := contacts_compatible cycle large inj rim longest avoid fresh ((mem i).mp hi) ((mem _).mp hj)
    simp [compatibleRimContacts,next] at h
  have ndA : A.Nodup := (List.nodup_finRange _).filter _
  have disjoint : (A++shifted).Nodup := List.nodup_append.mpr
    ⟨ndA,ndA.map next (fun _ _ ne same => ne (nextInj same)),by
      intro x hx y hy eq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact nonconsecutive i hi (eq ▸ hx)⟩
  have lengthA : A.length=G.neighbourCountOn cycle v := List.countP_eq_length_filter.symm
  have lengthBoth : m≤(A++shifted).length := by
    simp only [List.length_append,List.length_map,shifted,lengthA]
    omega
  have covers (i : Fin m) : i∈A++shifted := by
    apply Classical.byContradiction
    intro off
    have nd := List.nodup_cons.mpr ⟨off,disjoint⟩
    have h := nd.length_le_of_subset
      (show (i::A++shifted)⊆List.finRange m from fun x _ => List.mem_finRange x)
    rw [List.length_cons,List.length_finRange] at h
    omega
  have alternate (i : Fin m) : bit i ≠ bit (cycleStep i 1) := by
    intro same
    have bitMem (j : Fin m) : j∈A ↔ bit j = true := by simp [A]
    cases value : bit i
    · have notI : i∉A := fun h => Bool.false_ne_true (value.symm.trans ((bitMem i).mp h))
      have notNext : next i∉A := fun h =>
        Bool.false_ne_true ((value.symm.trans same).trans ((bitMem _).mp h))
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp ((List.mem_append.mp (covers (next i))).resolve_left notNext)
      exact notI (nextInj eq ▸ hj)
    · exact nonconsecutive i ((bitMem i).mpr value) ((bitMem _).mpr (same.symm.trans value))
  have ta : bit a = true := by simpa [bit,Graph.neighbourProfile] using va
  have tb : bit b = true := by simpa [bit,Graph.neighbourProfile] using vb
  exact ((alternating_cycle_colours (by omega) bit alternate).2 a b).mp (ta.trans tb.symm)


theorem MinimalDensityCounterexample.not_small_order {G : Graph n}
    (h : MinimalDensityCounterexample G) (lo : 21≤n) : 23≤n := by
  apply Nat.le_of_not_gt
  intro below
  have exactDegree : densityMinDegree n=10 := by unfold densityMinDegree; simp [show n≤30 by omega]
  have minTen (v : Fin n) : 10≤G.degreeIn (List.finRange n) v := by
    simpa only [exactDegree] using h.degree_lower lo v
  have cycleTwenty : G.HasCycleAtLeast 20 := by
    simpa only [exactDegree] using h.circumference_lower lo
  let admissible (m : Nat) := 20≤m ∧ ∃ cycle : Fin m → Fin n,
    Function.Injective cycle ∧ ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
  obtain ⟨m,⟨large,cycle,inj,rim⟩,maximal⟩ := exists_maximal_nat_of_bound admissible n cycleTwenty
    (by rintro _ ⟨_,f,hf,_⟩; exact VertexSubset.order_le ⟨_,f,hf⟩)
  have small : m≤n := VertexSubset.order_le ⟨_,cycle,inj⟩
  have longest : ¬ G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,length,f,hf,edges⟩
    have bound := maximal k (show admissible k from ⟨by omega,f,hf,edges⟩)
    omega
  obtain ⟨outside,nd,fresh,complete,perm,len⟩ := Graph.partition_around cycle inj
  let vertices := (List.finRange m).map cycle
  let H := G.induced cycle
  have noOutside := G.longest_cycle_exterior_independent_of_degree cycle (by omega) inj rim
    longest minTen (by omega)
  have stable : ∀ a∈outside, ∀ b∈outside, ¬ G.Adj a b :=
    fun a ha b hb => noOutside a b (fresh a ha) (fresh b hb)
  have contacts (v) (hv : v∈outside) : G.neighbourCountOn cycle v=10 := by
    have degree : G.degreeIn (List.finRange n) v =
        G.degreeIn outside v+G.neighbourCountOn cycle v := by
      rw [← G.cycle_degree_eq_contacts,← G.degreeIn_append]
      exact perm.countP_eq _
    have zero := degreeIn_eq_zero (stable v hv)
    have lower := minTen v
    have positive := List.length_pos_of_mem hv
    have upper := G.cycle_contacts_le_half cycle (by omega) inj rim longest (fresh v hv)
    omega
  have total := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at total
  have zero : G.edgeCountIn outside=0 := by
    have eq := G.edgeCountIn_eq_cross_sum outside [] stable (by simp)
    have allZero : (outside.map (G.degreeIn [])).sum=0 := by
      change (outside.map (Function.const (Fin n) 0)).sum=0
      simp only [List.map_const,List.sum_replicate_nat,Nat.mul_zero]
    rw [List.append_nil,allZero] at eq
    exact eq
  have sum : (outside.map (G.degreeIn vertices)).sum = outside.length*10 := by
    rw [List.map_congr_left (g:=fun _ => 10) (fun v hv => (G.cycle_degree_eq_contacts cycle v).trans (contacts v hv))]
    change (outside.map (Function.const (Fin n) 10)).sum = _
    rw [List.map_const,List.sum_replicate_nat]
  have count : H.edgeCount=G.edgeCountIn vertices := by
    rw [← H.edgeCountIn_finRange, G.edgeCountIn_induced]
  change G.edgeCount=G.edgeCountIn outside+G.edgeCountIn vertices+(outside.map (G.degreeIn vertices)).sum at total
  rw [zero,← count,sum] at total
  have table : ∀ (k l : Fin 23), 21≤k.val → 20≤l.val → l.val≤k.val →
      denseTailFloor l.val+10*(k.val-l.val)≤densityBound k.val+1 := by decide
  have arith := table ⟨n,by omega⟩ ⟨m,by omega⟩ lo large small
  change denseTailFloor m+10*(n-m)≤densityBound n+1 at arith
  have dense := h.dense
  have bip := bipartite_of_dense_tail_hamiltonian m H large (by omega) (by omega)
    id (fun _ _ eq => eq) rim (h.restrictions.induced cycle inj).noCycle
  obtain ⟨part,across⟩ := bip
  have rimAcross (i : Fin m) : part i≠part (cycleStep i 1) := across _ _ (rim i)
  obtain ⟨even,evenPart⟩ := alternating_cycle_colours (by omega) part rimAcross
  rcases G.even_cycle_parity_obstruction cycle inj h.not_bipartite minTen (by omega) with chord | mixed | wrong
  · obtain ⟨i,j,parity,adj⟩ := chord
    exact across i j adj ((evenPart i j).mpr parity)
  · obtain ⟨v,hv,a,b,parity,va,vb⟩ := mixed
    have vOutside := complete v hv
    have count := contacts v vOutside
    have positive := List.length_pos_of_mem vOutside
    exact parity (half_rim_contacts_same_parity cycle (by omega) inj rim longest h.restrictions.noCycle hv
      (by omega) va vb)
  · obtain ⟨x,y,hx,hy,xy,_⟩ := wrong
    exact noOutside x y hx hy xy

theorem density_bound_through_twenty_two {G : Graph n}
    (lo : 20 ≤ n) (hi : n ≤ 22) (restricted : DensityRestrictions G) :
    G.edgeCount ≤ densityBound n := by
  apply Nat.le_of_not_gt
  intro dense
  obtain ⟨m,upper,H,h⟩ := exists_minimal_density_counterexample lo (by omega) restricted dense
  have lower := h.not_small_order h.order_gt_twenty
  omega

/-- The order-twenty base and the two smallest minimal orders reduce
the hereditary proof to least-order violations at orders 23 through 41. -/
theorem edgeCount_le_densityBound_of_minimal_exclusion
    (exclude : ∀ (n : Nat) (G : Graph n), 23≤n → MinimalDensityCounterexample G → False)
    {G : Graph n} (lo : 20≤n) (hi : n≤41) (restricted : DensityRestrictions G) :
    G.edgeCount≤densityBound n := by
  apply Nat.le_of_not_gt
  intro dense
  obtain ⟨m,_,H,h⟩ := exists_minimal_density_counterexample lo hi restricted dense
  exact exclude m H (h.not_small_order h.order_gt_twenty) h


/-- The two directions of the rim distance of an exterior path up to
eight edges. The shortest open arc must not extend the longest cycle,
and the arc of length nine minus the exterior length cannot close C11. -/
def compatiblePathContacts (length : Nat) (a b : Fin m) : Bool :=
  !((List.range (length+1)).any (fun k =>
      cycleStep a (k+1) == b || cycleStep b (k+1) == a) ||
    cycleStep a (9-length) == b || cycleStep b (9-length) == a)

private theorem compatiblePathContacts_sound {G : Graph n} (cycle : Fin m → Fin n)
    (big : 20≤m) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ ContainsC11 G)
    {x y : Fin n} {d : Nat} (short : d≤8) (P : G.SimplePath d x y)
    (out : ∀ i j, P.vertex i ≠ cycle j) {a b : Fin m}
    (ax : G.Adj x (cycle a)) (by' : G.Adj y (cycle b)) :
    compatiblePathContacts d a b = true := by
  have distinct (s : Fin m) (k : Nat) (positive : 0<k) (sm : k<m) : s ≠ cycleStep s k := by
    intro eq
    have h : cycleStep s (⟨0,by omega⟩ : Fin m).val = cycleStep s (⟨k,sm⟩ : Fin m).val :=
      (Fin.ext (Nat.mod_eq_of_lt s.isLt)).trans eq
    have size := congrArg Fin.val (cycleRotation_injective s h)
    change 0=k at size
    omega
  have noShort {x y : Fin n} (Q : G.SimplePath d x y) (outside : ∀ i j, Q.vertex i≠cycle j)
      (u : Fin m) (k : Nat) (pos : 0<k) (little : k≤d+1)
      (left : G.Adj x (cycle u)) (right : G.Adj y (cycle (cycleStep u k))) : False := by
    obtain ⟨ear,inside⟩ := G.attach_exterior_path cycle inj (distinct u k pos (by omega))
      Q outside (G.symmetric left) right
    have bound := G.longestCycle_ear_bound cycle inj rim longest u k pos (by omega)
      (by omega : 0<d+2) ear inside
    omega
  have noEleven {x y : Fin n} (Q : G.SimplePath d x y) (outside : ∀ i j, Q.vertex i≠cycle j)
      (u : Fin m) (left : G.Adj x (cycle u))
      (right : G.Adj y (cycle (cycleStep u (9-d)))) : False := by
    let verts := (List.finRange m).map cycle
    have nd : verts.Nodup := (List.nodup_finRange m).map cycle (fun _ _ ne eq => ne (inj eq))
    have mem (i : Fin m) : cycle i∈verts := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    let core := G.path_along_cycle cycle inj rim u (l:=9-d) (by omega)
    apply avoid
    exact containsC11_of_exterior_and_interior_paths nd (mem u) (mem (cycleStep u (9-d)))
      (fun eq => distinct u (9-d) (by omega) (by omega) (inj eq)) Q
      (fun i hi => by obtain ⟨j,_,eq⟩ := List.mem_map.mp hi; exact outside i j eq.symm)
      (G.symmetric left) right
      ⟨core.reverse,fun i => mem (cycleStep u i.rev.val)⟩ (by omega) (by omega)
  have reverseOutside (i j) : P.reverse.vertex i≠cycle j := out i.rev j
  have arcs : (List.range (d+1)).any (fun k =>
      cycleStep a (k+1) == b || cycleStep b (k+1) == a) = false := by
    apply Bool.eq_false_iff.mpr
    intro conflict
    obtain ⟨k,mem,h⟩ := List.any_eq_true.mp conflict
    have small := List.mem_range.mp mem
    rcases Bool.or_eq_true_iff.mp h with forward | backward
    · exact noShort P out a (k+1) (by omega) (by omega) ax ((beq_iff_eq.mp forward).symm ▸ by')
    · exact noShort P.reverse reverseOutside b (k+1) (by omega) (by omega) by' ((beq_iff_eq.mp backward).symm ▸ ax)
  have fwd : cycleStep a (9-d) ≠ b := fun eq => noEleven P out a ax (eq.symm ▸ by')
  have rev : cycleStep b (9-d) ≠ a := fun eq => noEleven P.reverse reverseOutside b by' (eq.symm ▸ ax)
  simp [compatiblePathContacts,arcs,fwd,rev]

def rawPairCheck (m : Nat) (rule : ContactRule) : Bool :=
  rimSelectionsCheck (@compatibleRimContacts m)
    (fun A => decide (((List.finRange m).filter fun b =>
      A.all (fun a => compatiblePathContacts rule.1 a b)).length ≤ rule.2.2))
    rule.2.1 m [] (List.finRange m)

theorem contact_rule_sound {G : Graph n} (cycle : Fin m → Fin n)
    (big : 20≤m) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ ContainsC11 G)
    (rule : ContactRule) (short : rule.1≤8) (certified : rawPairCheck m rule = true)
    {x y : Fin n} (P : G.SimplePath rule.1 x y) (out : ∀ i j, P.vertex i≠cycle j)
    (lower : rule.2.1≤G.neighbourCountOn cycle x) :
    G.neighbourCountOn cycle y≤rule.2.2 := by
  classical
  let selected (v : Fin n) := (List.finRange m).filter (G.neighbourProfile cycle v)
  have eq (v) : (selected v).length=G.neighbourCountOn cycle v := List.countP_eq_length_filter.symm
  have realize (v i) : i∈selected v ↔ G.Adj v (cycle i) := by simp [selected,Graph.neighbourProfile]
  have outside (i : Fin m) : x≠cycle i := P.first ▸ out 0 i
  have yes := rimSelectionsCheck_sound (@compatibleRimContacts m)
    (fun A => decide (((List.finRange m).filter fun b =>
      A.all (fun a => compatiblePathContacts rule.1 a b)).length ≤ rule.2.2))
    rule.2.1 (G.neighbourProfile cycle x)
    (fun i j ai aj => contacts_compatible cycle (by omega) inj rim longest avoid outside
      (of_decide_eq_true ai) (of_decide_eq_true aj)) m [] (List.finRange m)
    (by simpa only [List.nil_append,←eq x] using lower) certified
  let allowed := (List.finRange m).filter (fun b => (selected x).all
    (fun a => compatiblePathContacts rule.1 a b))
  have allowedSize : allowed.length≤rule.2.2 := by
    apply of_decide_eq_true
    simpa only [List.nil_append] using yes
  have sub : selected y ⊆ allowed := by
    intro b hb
    refine List.mem_filter.mpr ⟨List.mem_finRange _,List.all_eq_true.mpr ?_⟩
    intro a ha
    exact compatiblePathContacts_sound cycle big inj rim longest avoid short P out
      ((realize x a).mp ha) ((realize y b).mp hb)
  have nd : (selected y).Nodup := (List.nodup_finRange _).filter _
  rw [←eq y]
  exact Nat.le_trans (nd.length_le_of_subset sub) allowedSize

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

def bfgDegree (n : Nat) : Nat := if n=31 then 11 else 10

theorem bfg_minimum {G : Graph n} (h : MinimalDensityCounterexample G)
    (orders : degreeThresholdOrder n) :
    ∀ v, bfgDegree n ≤ G.degreeIn (List.finRange n) v := by
  have eq : bfgDegree n = densityMinDegree n := by
    rcases orders with ⟨lo,hi⟩ | rfl
    · simp [bfgDegree,densityMinDegree,show n≤30 by omega,show n≠31 by omega]
    · decide
  intro v
  rw [eq]
  exact h.degree_lower h.order_gt_twenty v

def bfgRimCap (m : Nat) : Nat :=
  if m%2=0 then m/2
  else if m=21 then 8 else if m=25 then 10 else if m=29 then 11 else 9

/-- Additional path bounds needed by the exterior edge budget. Each
entry is checked against the contact patterns on the rim. -/
def bfgExteriorRules (n m : Nat) : List ContactRule :=
  match n,m with
  | 28,20 => [(1,7,2),(3,4,4)]
  | 31,22 => [(1,7,3),(2,6,4),(3,5,3),(6,3,3)]
  | 31,23 => [(2,5,4),(5,4,4)]
  | 31,24 => [(1,8,3),(3,5,5)]
  | 31,25 => [(1,6,6)]
  | 31,26 => [(1,7,6)]
  | 31,27 => [(3,8,2)]
  | 31,28 => [(1,9,4)]
  | _,_ => []

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

/-- A growing set of contacts can only shrink the opposite neighbourhood. -/
private def pairCandidates (compatible : V → V → Bool) (sites selected : List V) : List V :=
  sites.filter fun v => selected.all (fun u => compatible u v)

/-- Check a bound on opposite contacts, stopping once the bound is already
met or the selected contacts cannot reach the required minimum. -/
private def rimPairThresholdCheck (compatible opposite : V → V → Bool) (minimum cap : Nat) :
    Nat → Nat → List V → List V → Bool
  | 0, count, options, candidates =>
      decide (candidates.length ≤ cap ∨ count + options.length < minimum)
  | fuel+1, count, options, candidates =>
      if candidates.length ≤ cap ∨ count + options.length < minimum then true
      else if minimum ≤ count then false
      else match options with
        | [] => false
        | x :: xs =>
          rimPairThresholdCheck compatible opposite minimum cap fuel count xs candidates &&
          rimPairThresholdCheck compatible opposite minimum cap fuel (count+1)
            (xs.filter (compatible x)) (candidates.filter (opposite x))

private theorem rimSelectionsCheck_from_accept [BEq V]
    (compatible : V → V → Bool) (accept : List V → Bool) (minimum : Nat)
    (monotone : ∀ a b, a ⊆ b → accept a = true → accept b = true)
    (fuel : Nat) (selected options : List V) (fits : options.length ≤ fuel)
    (accepted : accept selected = true) :
    rimSelectionsCheck compatible accept minimum fuel selected options = true := by
  induction fuel generalizing selected options with
  | zero =>
    have empty : options = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    simp [rimSelectionsCheck, empty, accepted]
  | succ fuel ih =>
    cases options with
    | nil => simp [rimSelectionsCheck, accepted]
    | cons x xs =>
      have fitsTail : xs.length ≤ fuel := by simp at fits; omega
      have fitsFiltered := Nat.le_trans (List.length_filter_le (compatible x) xs) fitsTail
      have extended := monotone selected (selected++[x]) (fun _ h => List.mem_append_left _ h) accepted
      have left := ih selected xs fitsTail accepted
      have right := ih (selected++[x]) (xs.filter (compatible x)) fitsFiltered extended
      simp [rimSelectionsCheck, left, right]

private theorem rimSelectionsCheck_from_threshold [BEq V]
    (compatible opposite : V → V → Bool) (sites : List V) (minimum cap : Nat)
    (fuel : Nat) (selected options : List V) (fits : options.length ≤ fuel)
    (checked : rimPairThresholdCheck compatible opposite minimum cap fuel selected.length options
      (pairCandidates opposite sites selected) = true) :
    rimSelectionsCheck compatible
      (fun s => decide ((pairCandidates opposite sites s).length ≤ cap))
      minimum fuel selected options = true := by
  let accept := fun s => decide ((pairCandidates opposite sites s).length ≤ cap)
  change rimSelectionsCheck compatible accept minimum fuel selected options = true
  have monotone (a b : List V) (sub : a ⊆ b) (h : accept a = true) : accept b = true := by
    have le : (pairCandidates opposite sites b).length ≤ (pairCandidates opposite sites a).length := by
      have filtered : (pairCandidates opposite sites a).filter (fun x => b.all (opposite · x)) =
          pairCandidates opposite sites b := by
        simp only [pairCandidates,List.filter_filter]
        apply List.filter_congr
        intro x _
        cases good : b.all (opposite · x)
        · rfl
        · have ok : a.all (opposite · x) = true :=
            List.all_eq_true.mpr (fun u hu => List.all_eq_true.mp good u (sub hu))
          simp [ok]
      rw [← filtered]
      exact List.length_filter_le _ _
    exact decide_eq_true (Nat.le_trans le (of_decide_eq_true h))
  induction fuel generalizing selected options with
  | zero =>
    simp only [rimPairThresholdCheck, decide_eq_true_eq] at checked
    rcases checked with good | few
    · exact rimSelectionsCheck_from_accept compatible accept minimum monotone _ _ _ fits (decide_eq_true good)
    · simp [rimSelectionsCheck, few]
  | succ fuel ih =>
    by_cases good : (pairCandidates opposite sites selected).length ≤ cap
    · exact rimSelectionsCheck_from_accept compatible accept minimum monotone _ _ _ fits (decide_eq_true good)
    by_cases few : selected.length + options.length < minimum
    · simp [rimSelectionsCheck, few]
    have nf : ¬ ((pairCandidates opposite sites selected).length ≤ cap ∨ selected.length + options.length < minimum) :=
      fun h => h.elim good few
    by_cases reached : minimum ≤ selected.length
    · simp [rimPairThresholdCheck,nf,reached] at checked
    cases options with
    | nil =>
      simp [rimPairThresholdCheck,reached] at checked
      exact False.elim (nf (by simpa using checked))
    | cons x xs =>
      have fitsTail : xs.length ≤ fuel := by simp at fits; omega
      have fitsFiltered := Nat.le_trans (List.length_filter_le (compatible x) xs) fitsTail
      have filtered : (pairCandidates opposite sites selected).filter (opposite x) =
          pairCandidates opposite sites (selected++[x]) := by
        simp only [pairCandidates,List.filter_filter,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
        apply List.filter_congr
        intro _ _
        exact Bool.and_comm _ _
      simp only [rimPairThresholdCheck,ite_eq_right nf,ite_eq_right reached] at checked
      obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp checked
      have off' := ih selected xs fitsTail off
      have on' := ih (selected++[x]) (xs.filter (compatible x)) fitsFiltered
        (by simpa only [List.length_append,List.length_cons,List.length_nil,filtered, Nat.zero_add] using on)
      simp [rimSelectionsCheck, off', on']

def fastContactRuleCheck (m : Nat) (rule : ContactRule) : Bool :=
  rimPairThresholdCheck (@compatibleRimContacts m) (compatiblePathContacts rule.1)
    rule.2.1 rule.2.2 m 0 (List.finRange m) (List.finRange m)

theorem rawPairCheck_of_fastContactRuleCheck {m : Nat} {rule : ContactRule}
    (checked : fastContactRuleCheck m rule = true) : rawPairCheck m rule = true := by
  unfold rawPairCheck
  apply rimSelectionsCheck_from_threshold
  · simp
  · have eq : pairCandidates (compatiblePathContacts rule.1) (List.finRange m) [] = List.finRange m :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [eq]
    exact checked

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule28_20 :
    (bfgExteriorRules 28 20).all (fun r => decide (r.1≤8) && rawPairCheck 20 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩, ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule31_22 :
    (bfgExteriorRules 31 22).all (fun r => decide (r.1≤8) && rawPairCheck 22 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩, ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩, ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩, ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule31_23 :
    (bfgExteriorRules 31 23).all (fun r => decide (r.1≤8) && rawPairCheck 23 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩, ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule31_24 :
    (bfgExteriorRules 31 24).all (fun r => decide (r.1≤8) && rawPairCheck 24 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩, ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule31_25 :
    (bfgExteriorRules 31 25).all (fun r => decide (r.1≤8) && rawPairCheck 25 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  exact ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule31_26 :
    (bfgExteriorRules 31 26).all (fun r => decide (r.1≤8) && rawPairCheck 26 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  exact ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule31_27 :
    (bfgExteriorRules 31 27).all (fun r => decide (r.1≤8) && rawPairCheck 27 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  exact ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgContactRule31_28 :
    (bfgExteriorRules 31 28).all (fun r => decide (r.1≤8) && rawPairCheck 28 r) = true := by
  simp only [bfgExteriorRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  exact ⟨by decide, rawPairCheck_of_fastContactRuleCheck (by decide +kernel)⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgRimCap21 :
    rimSelectionsCheck (@compatibleRimContacts 21) (fun _ => false)
      (bfgRimCap 21+1) 21 [] (List.finRange 21) = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgRimCap23 :
    rimSelectionsCheck (@compatibleRimContacts 23) (fun _ => false)
      (bfgRimCap 23+1) 23 [] (List.finRange 23) = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgRimCap25 :
    rimSelectionsCheck (@compatibleRimContacts 25) (fun _ => false)
      (bfgRimCap 25+1) 25 [] (List.finRange 25) = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgRimCap27 :
    rimSelectionsCheck (@compatibleRimContacts 27) (fun _ => false)
      (bfgRimCap 27+1) 27 [] (List.finRange 27) = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgRimCap29 :
    rimSelectionsCheck (@compatibleRimContacts 29) (fun _ => false)
      (bfgRimCap 29+1) 29 [] (List.finRange 29) = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgRimCap_sound {G : Graph n} (cycle : Fin m → Fin n)
    (large : 20≤m) (small : m≤30) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsC11 G)
    (v : Fin n) (outside : ∀ i, v≠cycle i) :
    G.neighbourCountOn cycle v≤bfgRimCap m := by
  classical
  by_cases even : m%2=0
  · simpa [bfgRimCap,even] using G.cycle_contacts_le_half cycle (by omega) inj rim longest outside
  have checked (q : Nat) (lo : 20≤q) (hi : q≤30) (odd : q%2≠0) :
      rimSelectionsCheck (@compatibleRimContacts q) (fun _ => false)
        (bfgRimCap q+1) q [] (List.finRange q) = true := by
    rcases (show q=21 ∨ q=23 ∨ q=25 ∨ q=27 ∨ q=29 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact bfgRimCap21
    · exact bfgRimCap23
    · exact bfgRimCap25
    · exact bfgRimCap27
    · exact bfgRimCap29
  apply Nat.le_of_not_gt
  intro tooLarge
  have check := checked m large small even
  have nowhere := rimSelectionsCheck_sound (@compatibleRimContacts m) (fun _ => false)
    (bfgRimCap m+1) (G.neighbourProfile cycle v)
    (fun a b ha hb => contacts_compatible cycle (by omega) inj rim longest avoid outside
      (of_decide_eq_true ha) (of_decide_eq_true hb))
    m [] (List.finRange m)
    (by simp only [List.nil_append,←List.countP_eq_length_filter]; exact tooLarge) check
  contradiction

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgExteriorRules_checked (n m : Nat) (large : 20≤m) (small : m≤30)
    (orders : degreeThresholdOrder n) :
    (bfgExteriorRules n m).all (fun r => decide (r.1≤8) && rawPairCheck m r) = true := by
  unfold bfgExteriorRules
  split
  · exact bfgContactRule28_20
  · exact bfgContactRule31_22
  · exact bfgContactRule31_23
  · exact bfgContactRule31_24
  · exact bfgContactRule31_25
  · exact bfgContactRule31_26
  · exact bfgContactRule31_27
  · exact bfgContactRule31_28
  · rfl

/-- A fixed edge order accelerates the three largest exterior searches.
Lean checks that this changes the order of the branches only. -/
def bfgExteriorOptions (n m : Nat) : List (Fin (n-m) × Fin (n-m)) :=
  let edges := edgePairs (n-m)
  if (n,m)=(28,20) then [12, 26, 6, 23, 9, 3, 27, 4, 22, 24, 15, 14, 10, 17, 1, 25, 5, 19, 2, 8, 18, 13, 7, 16, 21, 11, 20, 0].filterMap (fun i => edges[i]?) else
  if (n,m)=(31,22) then [23, 9, 21, 33, 19, 13, 27, 18, 10, 28, 16, 8, 34, 26, 31, 5, 30, 0, 25, 1, 3, 15, 11, 4, 2, 35, 20, 17, 32, 22, 24, 12, 7, 6, 14, 29].filterMap (fun i => edges[i]?) else
  if (n,m)=(31,23) then [21, 10, 8, 25, 11, 12, 26, 7, 2, 0, 4, 16, 22, 9, 17, 18, 15, 14, 20, 6, 1, 3, 19, 24, 5, 23, 13, 27].filterMap (fun i => edges[i]?) else
  edges

theorem bfgExteriorOptions_perm (n m : Nat) :
    (edgePairs (n-m)).Perm (bfgExteriorOptions n m) := by
  by_cases eq28_20 : (n,m)=(28,20)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq28_20
    decide +kernel
  by_cases eq31_22 : (n,m)=(31,22)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq31_22
    decide +kernel
  by_cases eq31_23 : (n,m)=(31,23)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq31_23
    decide +kernel
  simp [bfgExteriorOptions,eq28_20,eq31_22,eq31_23]

/-- Preorder certificates with explicit natural-number path encodings. -/

private def exteriorPlan27_20_0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [0, 68719476837], [0, 68719476836], [0, 68719476820], [0, 68719476835], [0, 68719476819], [0, 68719476803], [0, 68719476834], [0, 68719476818], [], [0, 68719476802], [], [0, 68719476802], [], [0, 68719476802], [0, 137438954306], [], [], [0, 68719476786], [], [0, 68719476786], [], [0, 68719476786], [0, 137438954546], [], [], [0, 68719476786], [], [0, 68719476786], [0, 137438954546], [], [], [0, 68719476786], [0, 137438954546], [0, 68719476786, 137438954531, 137438954276, 137438954787, 137438955043], [0, 68719476833], [0, 68719476817], [], [0, 68719476801], [], [0, 68719476801], [], []]

private def exteriorPlan27_20_1 : List (List Nat) :=
  [[], [], [], [0, 68719476801], [0, 137438954305], [0, 137438954081], [0, 137438954065], [0, 137438954049], [0, 68719476801, 68719476786, 68719476786, 68719476801, 68719476817, 68719476833], [], [], [0, 68719476785], [], [0, 68719476785], [], [], [], [], [], [0, 68719476785], [0, 137438954545], [0, 137438954081], [0, 137438954065], [0, 68719476785, 68719476802, 68719476785, 68719476802, 68719476817, 68719476833], [0, 137438954033], [], [], [0, 68719476785], [], [], [], [], [], [0, 68719476785], [0, 137438954545], [0, 137438954081], [0, 68719476818], [0, 137438954049], [0, 137438954033], [], [], [], [], [], [], [0, 68719476785], [0, 137438954545], [0, 68719476834], [0, 137438954065], [0, 137438954049], [0, 137438954033], [], [], [0, 68719476785, 137438954515, 137438954260, 137438954261, 137438954262], [0, 137438953794], [0, 137438954033, 137438953778, 68719476785, 206158446898, 206158450994, 206158455090], [], [], [], [0, 68719476769], [], [0, 68719476769], [], []]

private def exteriorPlan27_20_2 : List (List Nat) :=
  [[0, 68719476769], [0, 137438954529], [0, 137438954273], [], [], [0, 68719476769], [], [], [0, 68719476769], [0, 137438954049], [0, 137438954273], [], [], [], [0, 68719476769], [0, 137438954049], [0, 137438954273], [], [], [0, 137438954514], [0, 137438954049, 137438953794, 137438954004, 206158451010, 206158455106], [0, 137438954273, 68719476754, 137438953763, 206158446883, 206158450979, 206158455075], [], [], [], [0, 68719476769], [], [], [0, 68719476769], [0, 137438954529], [], [0, 137438954033], [0, 137438954529], [], [], [], [0, 68719476769], [0, 137438954529], [], [0, 137438954033], [0, 137438954529], [], [], [0, 137438954258], [0, 137438954529, 137438954258, 137438954258, 137438954529, 137438954770, 137438955026], [], [0, 137438954033, 137438953778, 137438954003, 206158450994, 206158455090], [0, 137438954529, 137438953778, 206158447123, 206158447153, 274878239524, 274878305060], [], [], [], [], [0, 68719476769], [0, 137438954049], [], [0, 137438954033], [0, 206158447153], [], [], [0, 137438954258], [0, 137438954049, 137438954258, 206158442818, 206158447123, 206158455106], [], [0, 137438954033, 137438954514, 137438954003, 206158446898, 206158455090], []]

private def exteriorPlan27_20_3 : List (List Nat) :=
  [[0, 137438954033, 137438953778, 206158443073, 206158447153, 206158455090], [0, 137438954785, 137438954033, 206158443073, 206158447153, 206158451249, 68719476833], [], [], [], [0, 137438954258], [0, 137438954049, 137438954258, 206158442818, 206158447123, 206158451010], [], [0, 137438954033, 137438954514, 137438954003, 206158446898, 206158450994], [], [0, 137438954033, 137438954770, 206158443073, 206158447153, 206158450994], [], [0, 137438954033, 137438953778, 206158443073, 206158447153, 206158451249], [0, 137438955041, 137438954033, 206158443073, 206158447153, 206158451249, 206158455345], [], [0, 68719476769, 137438954258, 137438954003, 137438954004, 137438954770, 137438955026], [0, 68719476769, 206158446898, 206158446883, 206158443028, 206158443029, 206158443030], [0, 68719476832], [], [0, 68719476816], [], [], [], [], [0, 68719476816], [0, 137438953808], [], [0, 68719476816], [0, 137438953808], [], [], [0, 68719476816], [0, 137438953808], [0, 68719476816, 68719476785, 68719476755, 68719476756, 68719476816, 68719476832], [], [], [], [0, 68719476816], [0, 137438953808], [0, 68719476816, 68719476769, 68719476754, 68719476756, 68719476816, 68719476832], [], [0, 68719476816, 68719476769, 68719476754, 68719476755, 68719476816, 68719476832], [0, 68719476816, 68719476769, 68719476754, 68719476755, 137438954514, 68719476816, 68719476832], [], [], [0, 68719476800], [], [], [], [0, 68719476800], [0, 137438953792], [], [0, 68719476800], [0, 137438953792], [], [], [0, 68719476800], [0, 137438953792], [], [0, 68719476800], [0, 206158438720], [], [], []]

private def exteriorPlan27_20_4 : List (List Nat) :=
  [[], [0, 68719476800], [0, 137438953792], [], [0, 68719476800], [0, 137438953792], [], [], [0, 68719476800], [0, 137438953792], [], [0, 68719476800], [0, 206158438720], [], [], [], [], [], [], [], [], [], [], [0, 68719476800], [0, 137438954304], [0, 137438954080], [0, 137438954064], [0, 137438954048], [0, 68719476800, 68719476786, 68719476786, 68719476800, 68719476816, 68719476832], [0, 137438953824], [0, 137438953808], [0, 137438953792], [], [], [0, 68719476785], [0, 137438953808], [0, 137438953792], [], [], [], [0, 68719476769], [0, 137438953808], [0, 137438953792], [], [0, 68719476800, 68719476769, 68719476754, 68719476755, 68719476800, 68719476816, 68719476832], [0, 206158438720], [], [], [], [0, 68719476784], [], [], [0, 68719476784], [0, 137438953776], [], [0, 68719476784], [0, 206158438704], [], [], [], [0, 68719476784], [0, 137438953776], [], [0, 68719476784]]

private def exteriorPlan27_20_5 : List (List Nat) :=
  [[0, 206158438704], [], [], [], [], [], [], [], [], [], [], [0, 68719476784], [0, 137438954544], [0, 137438954080], [0, 137438954064], [0, 68719476784, 68719476802, 68719476784, 68719476802, 68719476816, 68719476832], [0, 137438954032], [0, 137438953824], [0, 137438953808], [], [0, 68719476801], [0, 137438953808], [0, 137438953776], [], [], [], [0, 68719476769], [0, 137438953808], [0, 68719476784, 68719476769, 68719476754, 68719476784, 68719476756, 68719476816, 68719476832], [0, 206158438704], [], [], [], [], [0, 68719476784], [0, 137438953776], [], [0, 68719476784], [0, 206158438704], [], [], [], [], [], [], [], [], [], [], [0, 68719476784], [0, 137438954544], [0, 137438954080], [0, 68719476818], [0, 137438954048], [0, 137438954032], [0, 137438953824], [0, 68719476817], [0, 137438953792], [0, 137438953776], [], [], [], [0, 68719476769], [0, 68719476784, 68719476769, 68719476769, 68719476784, 68719476800, 68719476817, 68719476832]]

private def exteriorPlan27_20_6 : List (List Nat) :=
  [[0, 137438953792], [0, 206158438704], [], [], [], [], [], [], [], [], [], [], [], [0, 68719476784], [0, 137438954544], [0, 68719476834], [0, 137438954064], [0, 137438954048], [0, 137438954032], [0, 68719476833], [0, 137438953808], [0, 137438953792], [0, 137438953776], [], [], [], [0, 68719476769], [0, 137438953808], [0, 137438953792], [0, 206158438704], [], [], [], [], [], [], [], [0, 68719476784, 137438954499, 137438954244, 137438954245, 137438954246], [0, 137438953538], [0, 137438954032, 137438953522, 68719476784, 206158446642, 206158450738, 206158454834], [0, 137438953824], [0, 137438953808], [0, 137438953537], [], [0, 137438953521], [], [0, 137438953521], [], [0, 137438953521], [], [0, 137438953776, 137438953521, 206158442816, 206158446896, 206158450992, 206158455088], [0, 274878050624], [], [], [], [0, 68719476769], [0, 137438953553], [0, 137438953792, 137438953537, 206158438720, 206158442561, 68719476800, 206158450753, 206158454849], [0, 206158438704, 137438953521, 206158438704, 68719476739, 206158435076, 206158435077, 274878300946], [], [], [], [], [0, 68719476768]]

private def exteriorPlan27_20_7 : List (List Nat) :=
  [[], [0, 68719476768], [0, 137438953760], [], [], [0, 68719476768], [0, 137438953760], [], [], [], [], [], [], [], [0, 68719476768], [0, 137438954528], [0, 137438954272], [0, 137438953824], [0, 137438953808], [], [0, 68719476801], [0, 137438953808], [], [], [0, 68719476785], [0, 137438953808], [0, 68719476768, 68719476785, 68719476768, 68719476755, 68719476756, 68719476816, 68719476832], [], [0, 137438953760], [0, 206158442784], [], [], [], [0, 68719476768], [0, 137438953760], [], [], [], [], [], [], [], [0, 68719476768], [0, 137438954048], [0, 137438954272], [0, 137438953824], [0, 68719476817], [0, 137438953792], [], [], [0, 68719476785], [0, 68719476768, 68719476785, 68719476768, 68719476785, 68719476800, 68719476817, 68719476832], [0, 137438953792], [], [0, 137438953760], [0, 206158442784], [], [], [], [], [], [], [], []]

private def exteriorPlan27_20_8 : List (List Nat) :=
  [[0, 68719476768], [0, 137438954048], [0, 137438954272], [0, 68719476833], [0, 137438953808], [0, 137438953792], [], [], [0, 68719476785], [0, 137438953808], [0, 137438953792], [], [0, 137438953760], [0, 206158442784], [], [], [], [], [], [], [], [0, 137438954498], [0, 137438954048, 137438953538, 137438953988, 206158450754, 206158454850], [0, 137438954272, 68719476738, 137438953507, 206158446627, 206158450723, 206158454819], [0, 137438953824], [0, 137438953808], [0, 137438953537], [], [], [0, 68719476785], [0, 137438953553], [0, 137438953792, 137438953537, 206158438465, 206158442816, 68719476800, 206158450753, 206158454849], [], [], [0, 137438953505], [], [0, 137438953505], [], [0, 137438953505], [], [0, 137438953760, 137438953505, 206158438720, 206158446880, 206158450976, 206158455072], [0, 274878112064], [0, 206158442784, 137438953505, 68719476738, 206158442784, 206158434820, 206158434821, 274878300691], [], [], [], [], [0, 68719476768], [0, 137438953760], [], [], [], [], [], [], [], [0, 68719476768], [0, 137438954528], [], [0, 137438954032], [0, 137438954528], [0, 137438953824], [0, 68719476817], []]

private def exteriorPlan27_20_9 : List (List Nat) :=
  [[0, 68719476801], [0, 68719476768, 68719476801, 68719476768, 68719476784, 68719476801, 68719476817, 68719476832], [0, 137438953776], [], [0, 137438953760], [], [0, 137438953760], [0, 206158446880], [], [], [], [], [], [], [], [], [0, 68719476768], [0, 137438954528], [], [0, 137438954032], [0, 137438954528], [0, 68719476833], [0, 137438953808], [], [0, 68719476801], [0, 137438953808], [0, 137438953776], [], [0, 137438953760], [], [0, 137438953760], [0, 206158446880], [], [], [], [], [], [], [], [0, 137438954242], [0, 137438954528, 137438954242, 137438954242, 137438954528, 137438954754, 137438955010], [], [0, 137438954032, 137438953522, 137438953987, 206158450738, 206158454834], [0, 137438954528, 137438953522, 206158447107, 206158447152, 274878235428, 274878300964], [0, 137438953824], [0, 137438953808], [], [0, 68719476801], [0, 137438953553], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158438449, 68719476784, 206158446896, 206158450737, 206158454833], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 68719476768, 206158442529, 206158446880, 206158450721, 206158454817], [], [], [0, 137438953505], [], [0, 137438953505], [], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158450976, 206158455072], [0, 137438953760, 206158435104, 274878050640, 274878112080, 274878239520, 274878305056]]

private def exteriorPlan27_20_10 : List (List Nat) :=
  [[0, 206158446880, 137438953505, 206158438704, 206158442784, 206158446880, 274878235156, 274878300692], [], [], [], [], [], [], [], [], [], [0, 68719476768], [0, 137438954048], [], [0, 137438954032], [0, 206158447152], [0, 68719476833], [0, 68719476817], [0, 137438953792], [0, 137438953776], [], [0, 137438953760], [], [0, 137438953760], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880], [], [], [], [], [], [], [], [0, 137438954242], [0, 137438954048, 137438954242, 206158442562, 206158447107, 206158454850], [], [0, 137438954032, 137438954498, 137438953987, 206158446642, 206158454834], [], [0, 137438954032, 137438953522, 206158443072, 206158447152, 206158454834], [0, 137438954784, 137438954032, 206158443072, 206158447152, 206158451248, 68719476832], [0, 137438953824], [0, 68719476817], [0, 137438953537], [], [0, 137438953521], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158438449, 206158442816, 206158446896, 206158450992, 206158454833], [], [], [0, 137438953505], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438720, 206158442529, 206158446880, 206158450976, 206158454817], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158446625, 206158450976, 206158454817], [], [], [0, 137438953505], [], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158446880, 206158455072], [0, 137438953760, 206158435104, 274878050624, 274878112064, 274878173984, 274878305056], [0, 206158450976, 137438953505, 206158438704, 206158442784, 206158446880, 206158450976, 68719476832], []]

private def exteriorPlan27_20_11 : List (List Nat) :=
  [[], [], [], [], [], [], [], [0, 137438954242], [0, 137438954048, 137438954242, 206158442562, 206158447107, 206158450754], [], [0, 137438954032, 137438954498, 137438953987, 206158446642, 206158450738], [], [0, 137438954032, 137438954754, 206158443072, 206158447152, 206158450738], [], [0, 137438954032, 137438953522, 206158443072, 206158447152, 206158451248], [0, 137438955040, 137438954032, 206158443072, 206158447152, 206158451248, 206158455344], [0, 68719476833], [0, 137438953808], [0, 137438953537], [], [0, 137438953521], [], [0, 137438953521], [], [0, 137438953521], [0, 137438953776, 137438953776, 68719476768, 206158442816, 206158446896, 206158450992, 206158455088], [], [], [0, 137438953505], [], [0, 137438953505], [], [0, 137438953505], [0, 137438953760, 137438953760, 206158438720, 68719476784, 206158446880, 206158450976, 206158455072], [], [], [0, 137438953505], [], [0, 137438953505], [0, 137438953760, 137438953760, 206158438704, 206158442784, 68719476800, 206158450976, 206158455072], [], [], [0, 137438953505], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880, 68719476816, 206158455072], [], [], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158446880, 206158450976], [0, 137438953760, 206158435104, 274878050624, 274878112064, 274878173984, 274878239520], [0, 206158455072, 137438953760, 206158438704, 206158442784, 206158446880, 206158450976, 206158455072], [], [], [], [], [], [], [0, 68719476768, 137438954242, 137438953987, 137438953988, 137438954754, 137438955010], [0, 68719476768, 206158446642, 206158446627, 206158443012, 206158443013, 206158443014], [0, 137438953569], [0, 137438953553], [0, 206158438465], [0, 137438953776, 206158438449, 206158438449, 68719476785, 206158446641, 206158450737, 206158454833], [], [0, 137438953760, 206158442529, 68719476769, 206158442529, 206158446625, 206158450721, 206158454817], []]

private def exteriorPlan27_20_12 : List (List Nat) :=
  [[0, 137438953760, 206158446625, 206158438449, 206158442529, 206158446625, 206158450721, 206158454817], [], [0, 137438953760, 206158450721, 206158438449, 206158442529, 206158446625, 206158450721, 206158454817], [], [0, 137438953760, 206158454817, 206158438449, 206158442529, 206158446625, 206158450721, 206158454817], [], [0, 206158442784, 206158442529, 206158435074, 206158434819, 206158434820, 274878239490, 274878305026], [0, 206158435104, 206158431009, 206158435074, 206158434819, 206158434820, 206158434821, 274878305056], [], [], [], [], [], [0, 68719476752], [], [0, 68719476752], [0, 137438954000], [], [], [0, 68719476752], [0, 137438954000], [], [], [], [0, 68719476752], [], [0, 68719476752], [0, 137438953808], [], [], [0, 68719476752], [0, 137438953808], [0, 68719476752, 68719476752, 137438954256, 137438954512, 68719476816, 68719476832], [], [], [], [0, 68719476752], [0, 137438953808], [0, 68719476752, 68719476752, 137438954000, 137438954512, 68719476816, 68719476832], [0, 137438954000, 68719476752, 137438954000, 137438954256, 68719476816, 68719476832], [], [], [], [0, 68719476752], [0, 137438954000], [], [], [], [0, 68719476752], [0, 137438953792], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438954256, 68719476800, 137438954768, 68719476832], [0, 206158442816], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438954000, 68719476800, 137438954768, 68719476832], [0, 206158438720], [0, 137438954000, 68719476752, 137438954000, 137438954256, 68719476800, 68719476832], [], []]

private def exteriorPlan27_20_13 : List (List Nat) :=
  [[], [], [0, 68719476752], [0, 137438953792], [], [], [0, 68719476752], [0, 137438953808], [0, 206158442816], [], [], [], [0, 68719476752], [0, 137438953808], [0, 206158438720], [0, 137438954000, 68719476752, 137438954000, 137438954256, 68719476800, 68719476816], [], [], [], [], [0, 68719476737], [0, 137438953553], [], [0, 137438953537], [], [0, 137438953537], [], [], [], [], [0, 137438953792, 137438953537, 206158446928, 206158451008, 206158455104], [0, 206158439952], [0, 274878058816], [0, 206158439440], [0, 137438953792, 137438953537, 68719476786, 68719476786, 206158446928, 206158451008, 206158455104], [], [], [0, 68719476752, 68719476737, 68719476785, 137438954497, 137438954753, 137438955009], [0, 137438953808, 137438953553, 206158442832, 206158446673, 137438953733, 206158454865], [], [0, 137438953792, 137438953537, 206158442816, 137438953732, 206158450753, 206158454849], [], [0, 137438953792, 137438953537, 206158442816, 206158446928, 206158451008, 206158454849], [], [0, 137438954256, 137438953537, 206158442816, 206158446928, 206158451008, 206158455104], [0, 274878050624], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954497, 137438954753, 137438955009], [0, 137438953808, 137438953553, 206158438736, 206158446673, 137438953733, 206158454865], [], [0, 137438953792, 137438953537, 206158438720, 137438953732, 206158450753, 206158454849], [], [0, 137438953792, 137438953537, 206158438720, 206158446928, 206158451008, 206158454849], [], [0, 137438954000, 137438953537, 206158438720, 206158446928, 206158451008, 206158455104], [0, 274878112064], [0, 137438954000, 68719476737, 137438953490, 137438953491, 206158438660, 206158438661, 206158438662], [], [], [], [], [0, 68719476752]]

private def exteriorPlan27_20_14 : List (List Nat) :=
  [[0, 137438954000], [], [], [], [0, 68719476752], [], [0, 68719476752], [0, 68719476752, 68719476752, 68719476784, 137438954512, 137438954768, 68719476832], [], [0, 137438953776], [0, 206158446896], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438954000, 68719476784, 137438954768, 68719476832], [0, 68719476752, 68719476752, 137438954000, 68719476784, 137438954512, 68719476832], [0, 206158438704], [], [], [], [], [0, 68719476752], [], [0, 68719476752], [0, 137438953808], [], [0, 137438953776], [0, 206158446896], [], [], [], [0, 68719476752], [0, 137438953808], [0, 68719476752, 68719476752, 137438954000, 68719476784, 137438954512, 68719476816], [0, 206158438704], [], [], [], [], [0, 68719476737], [0, 137438953553], [], [0, 68719476752, 68719476737, 137438954241, 68719476801, 137438954753, 137438955009], [0, 137438953808, 137438953553, 206158442577, 206158446928, 137438953733, 206158454865], [], [], [0, 137438953521], [], [0, 137438953521], [], [], [], [], [0, 137438953776, 137438953521, 206158442832, 206158450992, 206158455088], [0, 206158439952], [0, 274878058800], [0, 137438953776, 137438953521, 68719476802, 206158442832, 68719476802, 206158450992, 206158455088], [0, 274878050640], [], [0, 137438953776, 137438953521, 137438953731, 206158446896, 206158450737, 206158454833], [], [0, 137438953776, 137438953521, 206158442832, 206158446896, 206158450992, 206158454833], []]

private def exteriorPlan27_20_15 : List (List Nat) :=
  [[0, 206158446896, 137438953521, 206158442832, 206158446896, 206158450992, 206158455088], [0, 274878050640], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 137438954753, 137438955009], [0, 137438953808, 137438953553, 206158438736, 206158442577, 137438953733, 206158454865], [0, 68719476752, 68719476737, 137438953490, 206158438659, 137438953492, 206158438661, 206158438662], [], [], [0, 137438953776, 137438953521, 206158438704, 137438953731, 206158450737, 206158454833], [], [0, 137438953776, 137438953521, 206158438704, 206158442832, 206158450992, 206158454833], [], [0, 137438954000, 137438953521, 206158438704, 206158442832, 206158450992, 206158455088], [0, 206158439184, 206158434864, 274878050640, 274878112080, 274878239280, 274878304816], [0, 206158438704, 137438953521, 206158438704, 206158438659, 206158446896, 274878235410, 274878300946], [], [], [], [], [], [0, 68719476752], [0, 137438953792], [], [0, 137438953776], [], [0, 137438953776], [0, 206158450992], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438954000, 68719476784, 68719476800, 137438954768], [0, 206158438720], [0, 206158438704], [], [], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438954241, 137438954497, 68719476817, 137438955009], [], [0, 137438953537], [0, 137438953792, 137438953537, 206158442561, 137438953732, 206158451008, 206158454849], [], [], [0, 137438953521], [0, 137438953776, 137438953521, 137438953731, 206158446641, 206158450992, 206158454833], [], [], [0, 137438953521], [], [], [], [], [0, 137438953776, 137438953521, 206158442816, 206158446896, 206158455088], [0, 206158439952], [0, 68719476818], [0, 206158439440], [0, 274878050624], [], [0, 137438953776, 137438953521, 206158442816, 206158446896, 206158450992, 206158454833], []]

private def exteriorPlan27_20_16 : List (List Nat) :=
  [[0, 206158450992, 137438953521, 206158442816, 206158446896, 206158450992, 206158455088], [0, 274878050624], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 137438954497, 137438955009], [0, 68719476752, 68719476737, 137438953490, 137438953731, 137438953732, 137438954768, 137438955009], [], [0, 137438953792, 137438953537, 206158438720, 206158442561, 137438953732, 206158454849], [0, 206158438720, 137438953537, 206158438720, 274878104594, 137438954512, 206158451008, 274878301202], [], [], [0, 137438953776, 137438953521, 206158438704, 137438953731, 206158446641, 206158454833], [0, 206158438704, 137438953521, 206158438704, 137438954256, 274878169874, 206158450992, 274878300946], [], [], [0, 137438953776, 137438953521, 206158438704, 206158442816, 206158446896, 206158454833], [], [0, 137438954000, 137438953521, 206158438704, 206158442816, 206158446896, 206158455088], [0, 206158439184, 206158434864, 274878050624, 274878112064, 274878173744, 274878304816], [0, 206158438704, 137438953521, 206158438704, 206158442816, 206158446896, 206158450992, 68719476832], [], [], [], [], [], [0, 68719476737], [0, 137438953553], [], [0, 137438953537], [], [0, 137438953537], [0, 137438953792, 137438953537, 206158442561, 206158446928, 206158451008, 206158455104], [], [], [0, 137438953521], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158442832, 206158446641, 206158450992, 206158455088], [], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158442816, 206158446896, 206158450737, 206158455088], [], [], [], [], [], [0, 137438953776, 137438953521, 206158442816, 206158446896, 206158450992], [0, 68719476834], [0, 274878058800], [0, 206158439440], [0, 274878050624], [], [0, 206158455088, 137438953521, 206158442816, 206158446896, 206158450992, 206158455088], [0, 274878050624], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 137438954497, 137438954753], [0, 137438953808, 137438953553, 206158438736, 206158442577, 206158446673, 137438953733], [], [0, 137438953792, 137438953537, 206158438720, 206158442561, 137438953732, 206158450753], []]

private def exteriorPlan27_20_17 : List (List Nat) :=
  [[0, 137438953792, 137438953537, 206158438720, 206158442561, 206158446928, 206158451008], [0, 206158438720, 137438953792, 206158438720, 68719476784, 206158446928, 206158451008, 206158455104], [], [], [0, 137438953776, 137438953521, 206158438704, 137438953731, 206158446641, 206158450737], [], [0, 137438953776, 137438953521, 206158438704, 206158442832, 206158446641, 206158450992], [0, 206158438704, 137438953776, 206158438704, 206158442832, 68719476800, 206158450992, 206158455088], [], [], [0, 137438953776, 137438953521, 206158438704, 206158442816, 206158446896, 206158450737], [0, 206158438704, 137438953776, 206158438704, 206158442816, 206158446896, 68719476816, 206158455088], [], [], [0, 137438954000, 137438953521, 206158438704, 206158442816, 206158446896, 206158450992], [0, 206158439184, 206158434864, 274878050624, 274878112064, 274878173744, 274878239280], [0, 206158438704, 137438953776, 206158438704, 206158442816, 206158446896, 206158450992, 206158455088], [], [], [], [0, 68719476752, 68719476737, 137438954241, 137438954497, 137438954753, 137438955009], [], [0, 206158442561], [], [0, 206158442561], [], [0, 137438953792, 137438954241, 206158442561, 206158446673, 206158450753, 206158454849], [0, 274878050369], [], [], [0, 206158446641], [], [0, 206158446641], [], [0, 137438953776, 206158446641, 206158442577, 206158446641, 206158450737, 206158454833], [0, 274878050385], [], [], [0, 206158450737], [], [0, 137438953776, 206158450737, 206158442561, 206158446641, 206158450737, 206158454833], [0, 274878050369], [], [], [0, 137438953776, 206158454833, 206158442561, 206158446641, 206158450737, 206158454833], [0, 274878050369], [], [], [0, 206158446896, 206158446641, 206158446851, 206158442756, 206158442757, 206158442758], [0, 274877919554], [0, 274878050624, 274878050369, 206158434354, 206158442816, 343601664050, 343602708530, 343603757106], [], [0, 68719476752, 68719476737, 206158442514, 206158438659, 206158438660, 206158438661, 206158438662], [0, 206158438704, 68719476737, 206158430994, 206158438659, 206158438660, 206158438661, 206158438662], [], [], [], [], [], [0, 68719476752], [0, 137438954000], [], [], []]

private def exteriorPlan27_20_18 : List (List Nat) :=
  [[0, 68719476752], [], [0, 68719476752], [0, 68719476752, 68719476752, 68719476768, 137438954512, 137438954768, 68719476832], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 68719476768, 137438954256, 137438954768, 68719476832], [0, 68719476752, 68719476752, 68719476768, 137438954256, 137438954512, 68719476832], [], [], [0, 137438953760], [0, 206158446880], [0, 206158442784], [], [], [], [], [0, 68719476752], [], [0, 68719476752], [0, 137438953808], [], [], [0, 68719476752], [0, 137438953808], [0, 68719476752, 68719476752, 68719476768, 137438954256, 137438954512, 68719476816], [], [], [0, 137438953760], [0, 206158446880], [0, 206158442784], [], [], [], [], [0, 68719476737], [0, 137438953553], [], [0, 68719476752, 68719476737, 137438953985, 68719476801, 137438954753, 137438955009], [0, 137438953808, 137438953553, 206158438481, 206158446928, 137438953733, 206158454865], [], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 137438954753, 137438955009], [0, 137438953808, 137438953553, 206158438481, 206158442832, 137438953733, 206158454865], [0, 68719476752, 68719476737, 206158442754, 137438953491, 137438953492, 206158442757, 206158442758], [], [], [], [0, 137438953505], [], [0, 137438953505], [], [], [0, 137438954000, 137438953985, 206158438736, 274878240258, 274878305538], [0, 274878177616], [0, 274878112080], [], [0, 137438953760, 137438953505, 137438953730, 206158446880, 206158450721, 206158454817], [], [0, 137438953760, 137438953505, 206158438736, 206158446880, 206158450976, 206158454817], [], [0, 206158446880, 137438953505, 206158438736, 206158446880, 206158450976, 206158455072], [0, 274878112080]]

private def exteriorPlan27_20_19 : List (List Nat) :=
  [[], [], [0, 137438953760, 137438953505, 137438953730, 206158442784, 206158450721, 206158454817], [], [0, 137438953760, 137438953505, 206158438736, 206158442784, 206158450976, 206158454817], [], [0, 137438954256, 137438953505, 206158438736, 206158442784, 206158450976, 206158455072], [0, 206158443024, 206158435104, 274878050640, 274878112080, 274878239520, 274878305056], [0, 206158442784, 137438953505, 206158442754, 206158442784, 206158446880, 274878235155, 274878300691], [], [], [], [], [], [0, 68719476752], [0, 137438953792], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 68719476768, 137438954256, 68719476800, 137438954768], [0, 206158442816], [], [], [0, 137438953760], [], [0, 137438953760], [0, 206158450976], [0, 206158442784], [], [], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954497, 68719476817, 137438955009], [], [0, 137438953537], [0, 137438953792, 137438953537, 206158438465, 137438953732, 206158451008, 206158454849], [], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 137438954497, 137438955009], [0, 68719476752, 68719476737, 137438953730, 137438953491, 137438953732, 137438954768, 137438955009], [], [0, 137438953792, 137438953537, 206158438465, 206158442816, 137438953732, 206158454849], [0, 206158442816, 137438953537, 206158442754, 206158442816, 137438954512, 206158451008, 68719476832], [], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 137438953730, 206158446625, 206158450976, 206158454817], [], [], [0, 137438953505], [], [], [0, 137438954000, 137438953985, 206158438720, 274878174722, 274878305282], [0, 206158439440, 206158435360, 274878054752, 274878177632, 274878305312], [0, 274878112064], [], [0, 137438953760, 137438953505, 206158438720, 206158446880, 206158450976, 206158454817], [], [0, 206158450976, 137438953505, 206158438720, 206158446880, 206158450976, 206158455072], [0, 274878112064], [], []]

private def exteriorPlan27_20_20 : List (List Nat) :=
  [[0, 137438953760, 137438953505, 137438953730, 206158442784, 206158446625, 206158454817], [0, 206158442784, 137438953505, 206158442754, 206158442784, 274878169619, 206158450976, 274878300691], [], [], [0, 137438953760, 137438953505, 206158438720, 206158442784, 206158446880, 206158454817], [], [0, 137438954256, 137438953505, 206158438720, 206158442784, 206158446880, 206158455072], [0, 206158443024, 206158435104, 274878050624, 274878112064, 274878173984, 274878305056], [0, 206158442784, 137438953505, 206158438720, 206158442784, 206158446880, 206158450976, 68719476832], [], [], [], [], [], [0, 68719476737], [0, 137438953553], [], [0, 137438953537], [], [0, 137438953537], [0, 137438953792, 137438953537, 206158438465, 206158446928, 206158451008, 206158455104], [], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 137438954497, 137438954753], [0, 137438953808, 137438953553, 206158438481, 206158442832, 206158446673, 137438953733], [], [0, 137438953792, 137438953537, 206158438465, 206158442816, 137438953732, 206158450753], [], [0, 137438953792, 137438953537, 206158438465, 206158442816, 206158446928, 206158451008], [0, 206158442816, 137438953792, 68719476768, 206158442816, 206158446928, 206158451008, 206158455104], [], [], [], [0, 137438953505], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438736, 206158446625, 206158450976, 206158455072], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438720, 206158446880, 206158450721, 206158455072], [], [], [], [0, 137438954000, 137438953985, 206158438720, 274878174466, 274878239746], [0, 206158439440, 206158435360, 274878054736, 274878177616, 274878239776], [0, 274878112064], [], [0, 206158455072, 137438953505, 206158438720, 206158446880, 206158450976, 206158455072], [0, 274878112064], [], [], [0, 137438953760, 137438953505, 137438953730, 206158442784, 206158446625, 206158450721], [], [0, 137438953760, 137438953505, 206158438736, 206158442784, 206158446625, 206158450976], [0, 206158442784, 137438953760, 206158438736, 206158442784, 68719476800, 206158450976, 206158455072], [], [], [0, 137438953760, 137438953505, 206158438720, 206158442784, 206158446880, 206158450721], [0, 206158442784, 137438953760, 206158438720, 206158442784, 206158446880, 68719476816, 206158455072], [], [], [0, 137438954256, 137438953505, 206158438720, 206158442784, 206158446880, 206158450976], [0, 206158443024, 206158435104, 274878050624, 274878112064, 274878173984, 274878239520]]

private def exteriorPlan27_20_21 : List (List Nat) :=
  [[0, 206158442784, 137438953760, 206158438720, 206158442784, 206158446880, 206158450976, 206158455072], [], [], [], [0, 68719476752, 68719476737, 137438953985, 137438954497, 137438954753, 137438955009], [], [0, 206158438465], [], [0, 206158438465], [], [0, 137438953792, 137438953985, 206158438465, 206158446673, 206158450753, 206158454849], [0, 274878111809], [0, 68719476752, 68719476737, 206158442754, 206158438419, 206158442756, 206158442757, 206158442758], [], [], [], [0, 206158446625], [], [0, 206158446625], [], [0, 137438953760, 206158446625, 206158438481, 206158446625, 206158450721, 206158454817], [0, 274878111825], [], [], [0, 206158450721], [], [0, 137438953760, 206158450721, 206158438465, 206158446625, 206158450721, 206158454817], [0, 274878111809], [], [], [0, 137438953760, 206158454817, 206158438465, 206158446625, 206158450721, 206158454817], [0, 274878111809], [], [], [0, 137438954000, 137438953985, 206158446850, 274878174466, 274878239746, 274878305282], [0, 206158439440, 206158439425, 206158435330, 206158438660, 343599748613, 343603761218], [0, 274878112064, 274878111809, 206158435330, 206158434339, 343601664035, 343602708515, 343603757091], [0, 206158442784, 68719476737, 206158442754, 206158430739, 206158442756, 206158442757, 206158442758], [], [], [], [], [], [], [0, 68719476752], [], [0, 68719476752], [0, 68719476752, 68719476752, 68719476768, 68719476784, 137438954512, 137438954768], [], [0, 137438953776], [0, 206158446896], [], [], [0, 137438953760], [0, 206158446880], [], [], [0, 137438953760], [0, 206158450976], [0, 206158446880], [], [], [], []]

private def exteriorPlan27_20_22 : List (List Nat) :=
  [[0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954241, 68719476817, 137438955009], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 68719476801, 137438955009], [0, 68719476752, 68719476737, 137438953730, 137438953731, 137438953492, 137438954768, 137438955009], [], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158438449, 137438953731, 206158450992, 206158454833], [], [0, 137438953776, 137438953521, 206158438449, 137438953731, 206158446896, 206158454833], [0, 206158446896, 137438953521, 206158446850, 137438954256, 206158446896, 206158450992, 68719476832], [], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 137438953730, 206158442529, 206158450976, 206158454817], [], [0, 137438953760, 137438953505, 137438953730, 206158442529, 206158446880, 206158454817], [0, 206158446880, 137438953505, 206158446850, 206158446851, 206158446880, 206158450976, 68719476832], [], [], [], [0, 137438953505], [], [], [0, 137438954000, 137438953985, 206158438704, 274878109186, 274878305026], [0, 274878177584], [], [0, 206158439184, 206158435104, 274878050656, 274878112096, 274878305056], [0, 274878178064], [], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158450976, 206158454817], [], [0, 206158442784, 137438953505, 206158438704, 206158442784, 206158450976, 206158455072], [0, 206158450976, 206158435104, 274878050656, 274878112096, 274878239520, 274878305056], [], [], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158446880, 206158454817], [], [0, 206158442784, 137438953505, 206158438704, 206158442784, 206158446880, 206158455072], [0, 206158446880, 206158435104, 274878050656, 274878112096, 274878173984, 274878305056], [0, 206158446880, 137438953505, 206158438704, 206158442784, 206158446880, 206158450976, 68719476832], [], [], [], [], [], [0, 68719476737], [0, 137438953553], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 68719476801, 137438954753], [0, 137438953808, 137438953553, 206158438481, 206158442577, 206158446928, 137438953733], [], [], [0, 137438953521], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158438449, 206158442832, 206158450992, 206158455088], [], [0, 137438953776, 137438953521, 206158438449, 137438953731, 206158446896, 206158450737], [], [0, 137438953776, 137438953521, 206158438449, 206158442832, 206158446896, 206158450992], [0, 206158446896, 137438953776, 68719476768, 206158442832, 206158446896, 206158450992, 206158455088]]

private def exteriorPlan27_20_23 : List (List Nat) :=
  [[], [], [], [0, 137438953505], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438736, 206158442529, 206158450976, 206158455072], [], [0, 137438953760, 137438953505, 137438953730, 206158442529, 206158446880, 206158450721], [], [0, 137438953760, 137438953505, 206158438736, 206158442529, 206158446880, 206158450976], [0, 206158446880, 137438953760, 206158438736, 68719476784, 206158446880, 206158450976, 206158455072], [], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158450721, 206158455072], [], [], [], [0, 137438954000, 137438953985, 206158438704, 274878108930, 274878239490], [0, 274878177584], [], [0, 206158439184, 206158435104, 274878050640, 274878112080, 274878239520], [0, 274878178064], [], [0, 206158442784, 137438953505, 206158438704, 206158442784, 206158450976, 206158455072], [0, 206158455072, 206158435104, 274878050640, 274878112080, 274878239520, 274878305056], [], [], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158446880, 206158450721], [0, 206158446880, 137438953760, 206158438704, 206158442784, 206158446880, 68719476816, 206158455072], [], [], [0, 206158442784, 137438953505, 206158438704, 206158442784, 206158446880, 206158450976], [0, 206158446880, 206158435104, 274878050640, 274878112080, 274878173984, 274878239520], [0, 206158446880, 137438953760, 206158438704, 206158442784, 206158446880, 206158450976, 206158455072], [], [], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954753, 137438955009], [0, 68719476752, 68719476737, 137438953730, 137438953731, 206158438420, 137438953733, 137438955009], [], [], [0, 206158438449], [], [0, 206158438449], [], [0, 137438953776, 137438953985, 206158438449, 206158442577, 206158450737, 206158454833], [0, 206158439184, 206158439169, 274878050385, 274878111825, 274878235185, 274878300721], [0, 206158446896, 206158438449, 206158446850, 206158446851, 206158438420, 274878235412, 274878300948], [], [], [], [0, 206158442529], [], [0, 206158442529], [], [0, 137438953760, 137438954241, 206158438481, 206158442529, 206158450721, 206158454817], [0, 206158443024, 206158443009, 274878050385, 274878111825, 274878235425, 274878300961], [0, 206158446880, 206158442529, 206158446850, 206158446851, 206158442516, 274878235156, 274878300692], [], [], []]

private def exteriorPlan27_20_24 : List (List Nat) :=
  [[0, 206158450721], [], [0, 137438953760, 206158442529, 206158438449, 206158442529, 206158450721, 206158454817], [0, 137438953760, 206158450721, 274878050401, 274878111841, 274878235425, 274878300961], [], [], [0, 137438953760, 206158442529, 206158438449, 206158442529, 206158450721, 206158454817], [0, 137438953760, 206158454817, 274878050385, 274878111825, 274878235425, 274878300961], [], [], [0, 137438954000, 137438953985, 206158442754, 274878108930, 274878239490, 274878305026], [0, 274878177584, 274878177329, 206158442754, 274878108930, 274878177584, 274878239490, 274878305026], [], [0, 206158439184, 206158439169, 206158435074, 206158438659, 343599683077, 343603761202], [0, 274878178064, 274878178049, 274878050640, 274878112080, 343601721680, 274878239520, 274878305056], [0, 206158446880, 68719476737, 206158446850, 206158446851, 206158430740, 206158446853, 206158446854], [], [], [], [], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954497, 68719476817], [], [0, 137438953537], [0, 137438953792, 137438953537, 206158438465, 206158442561, 137438953732, 206158451008], [], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158438449, 137438953731, 206158446641, 206158450992], [], [], [0, 137438953521], [0, 137438953776, 137438953521, 206158438449, 206158442816, 206158446896, 206158455088], [], [0, 137438953776, 137438953521, 206158438449, 206158442816, 206158446896, 206158450992], [0, 206158450992, 137438953776, 68719476768, 206158442816, 206158446896, 206158450992, 206158455088], [], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 137438953730, 206158442529, 206158446625, 206158450976], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438720, 206158442529, 206158446880, 206158455072], [], [0, 137438953760, 137438953505, 206158438720, 206158442529, 206158446880, 206158450976], [0, 206158450976, 137438953760, 206158438720, 68719476784, 206158446880, 206158450976, 206158455072], [], [], [], [0, 137438953505], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158446625, 206158455072], [], [0, 137438953760, 137438953505, 206158438704, 206158442784, 206158446625, 206158450976], [0, 206158450976, 137438953760, 206158438704, 206158442784, 68719476800, 206158450976, 206158455072], [], [], [], [], [0, 137438954000, 137438953985, 206158438704, 274878108674, 274878173954], [0, 206158439440, 206158435360, 274878054704, 274878108704, 274878177584]]

private def exteriorPlan27_20_25 : List (List Nat) :=
  [[], [0, 206158439184, 206158435104, 274878050624, 274878112064, 274878173984], [0, 274877989424], [], [0, 206158442784, 137438953505, 206158438704, 206158442784, 206158446880, 206158455072], [0, 206158455072, 206158435104, 274878050624, 274878112064, 274878173984, 274878305056], [], [], [0, 206158442784, 137438953505, 206158438704, 206158442784, 206158446880, 206158450976], [0, 206158450976, 206158435104, 274878050624, 274878112064, 274878173984, 274878239520], [0, 206158450976, 137438953760, 206158438704, 206158442784, 206158446880, 206158450976, 206158455072], [], [], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954497, 137438955009], [], [0, 206158438465], [0, 137438953792, 206158438465, 206158438465, 206158442561, 137438954497, 206158451008, 206158454849], [], [], [0, 206158438449], [0, 137438953776, 206158438449, 206158438449, 137438954241, 206158446641, 206158450992, 206158454833], [], [], [0, 206158438449], [], [0, 137438953776, 137438953985, 206158438449, 206158442561, 206158446641, 206158454833], [0, 206158439184, 206158439169, 274878050369, 274878111809, 274878169649, 274878300721], [0, 206158450992, 206158438449, 206158450946, 206158450947, 206158450948, 206158438421, 274878300949], [], [], [], [0, 206158442529], [0, 137438953760, 206158442529, 137438953985, 206158442529, 206158446625, 206158450976, 206158454817], [], [], [0, 206158442529], [], [0, 137438953760, 137438954241, 206158438465, 206158442529, 206158446625, 206158454817], [0, 206158443024, 206158443009, 274878050369, 274878111809, 274878169889, 274878300961], [0, 206158450976, 206158442529, 206158450946, 206158450947, 206158450948, 206158442517, 274878300693], [], [], [], [0, 206158446625], [], [0, 137438953760, 206158442529, 206158438449, 206158442529, 206158446625, 206158454817], [0, 137438953760, 206158446625, 274878050401, 274878111841, 274878169889, 274878300961], [0, 206158450976, 206158446625, 206158450946, 206158450947, 206158450948, 206158446613, 274878300693], [], [], [], [0, 137438953760, 206158442529, 206158438449, 206158442529, 206158446625, 206158454817], [0, 137438953760, 206158454817, 274878050369, 274878111809, 274878169889, 274878300961], [], [], [0, 137438954000, 137438953985, 206158442754, 274878108674, 274878173954, 274878305026], [0, 206158439440, 206158439425, 343600619586, 343599748611, 343601714691, 343603753026], [], [0, 206158439184, 206158439169, 343601668146, 343601668131, 343601668146, 343603757106], [0, 274878178064, 274878178049, 206158435074, 343598826531, 343598826276, 343603757616], [0, 206158450976, 68719476737, 206158450946, 206158450947, 206158450948, 206158430741, 206158450950], [], []]

private def exteriorPlan27_20_26 : List (List Nat) :=
  [[], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954497, 137438954753], [], [0, 206158438465], [], [0, 206158438465], [0, 137438953792, 206158438465, 206158438465, 206158442561, 206158446673, 206158450753, 206158455104], [], [], [0, 206158438449], [], [0, 206158438449], [0, 137438953776, 206158438449, 206158438449, 206158442577, 206158446641, 206158450737, 206158455088], [], [], [0, 206158438449], [0, 137438953776, 206158438449, 206158438449, 206158442561, 206158446641, 206158450737, 206158455088], [], [], [0, 137438953776, 137438953985, 206158438449, 206158442561, 206158446641, 206158450737], [0, 206158439184, 206158439169, 274878050369, 274878111809, 274878169649, 274878235185], [0, 206158455088, 206158438449, 206158455042, 206158455043, 206158455044, 274878239490, 274878305026], [], [], [], [0, 206158442529], [], [0, 206158442529], [0, 137438953760, 206158442529, 206158438481, 206158442529, 206158446625, 206158450721, 206158455072], [], [], [0, 206158442529], [0, 137438953760, 206158442529, 206158438465, 206158442529, 206158446625, 206158450721, 206158455072], [], [], [0, 137438953760, 137438954241, 206158438465, 206158442529, 206158446625, 206158450721], [0, 206158443024, 206158443009, 274878050369, 274878111809, 274878169889, 274878235425], [0, 206158455072, 206158442529, 206158455042, 206158455043, 206158455044, 274878239235, 274878304771], [], [], [], [0, 206158446625], [0, 137438953760, 206158446625, 206158438449, 206158442529, 206158446625, 206158450721, 206158455072], [], [], [0, 137438953760, 206158442529, 206158438449, 206158442529, 206158446625, 206158450721], [0, 137438953760, 206158446625, 274878050385, 274878111825, 274878169889, 274878235425], [0, 206158455072, 206158446625, 206158455042, 206158455043, 206158455044, 274878239236, 274878304772], [], [], [], [0, 137438953760, 206158442529, 206158438449, 206158442529, 206158446625, 206158450721], [0, 137438953760, 206158450721, 274878050369, 274878111809, 274878169889, 274878235425], [0, 206158455072, 206158450721, 206158455042, 206158455043, 206158455044, 206158455045, 274878304773], [], [], [], [0, 137438954000, 137438953985, 206158442754, 274878108674, 274878173954, 274878239490], [0, 206158439440, 206158439425, 343600615490, 343599748355, 343601714435, 343602704450], [], [0, 206158439184, 206158439169, 343601664050, 343601664035, 343601664050, 343602708530], [0, 274878178064, 274878178049, 206158435074, 343598760995, 343598760740, 343602709040], [0, 206158455072, 68719476737, 206158455042, 206158455043, 206158455044, 206158455045, 206158430742]]

private def exteriorPlan27_20_27 : List (List Nat) :=
  [[], [], [0, 68719476752, 137438953985, 137438953730, 137438953731, 137438953732, 137438953733, 137438953734], [0, 68719476752, 206158438449, 206158435074, 206158438419, 206158435076, 206158435077, 206158435078], [], [0, 68719476752, 206158442529, 206158442514, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 68719476752, 206158446625, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 68719476752, 206158450721, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 68719476752, 206158454817, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 206158442784, 206158442529, 206158442754, 206158438659, 206158438660, 206158438661, 274878305026], [0, 274878173984, 274878169889, 274878173954, 274878173699, 274878112004, 274878112005, 274878112006]]

private def exteriorPlan27_20 : List (List Nat) := [exteriorPlan27_20_0, exteriorPlan27_20_1, exteriorPlan27_20_2, exteriorPlan27_20_3, exteriorPlan27_20_4, exteriorPlan27_20_5, exteriorPlan27_20_6, exteriorPlan27_20_7, exteriorPlan27_20_8, exteriorPlan27_20_9, exteriorPlan27_20_10, exteriorPlan27_20_11, exteriorPlan27_20_12, exteriorPlan27_20_13, exteriorPlan27_20_14, exteriorPlan27_20_15, exteriorPlan27_20_16, exteriorPlan27_20_17, exteriorPlan27_20_18, exteriorPlan27_20_19, exteriorPlan27_20_20, exteriorPlan27_20_21, exteriorPlan27_20_22, exteriorPlan27_20_23, exteriorPlan27_20_24, exteriorPlan27_20_25, exteriorPlan27_20_26, exteriorPlan27_20_27].flatten

private def exteriorPlan27_21_0 : List (List Nat) :=
  [[], [], [], [], [0], [], [0], [0, 68719476800, 68719476816], [], [], [0], [0, 68719476784, 68719476816], [], [0, 68719476784, 68719476800], [], [], [], [0], [0, 137438953792], [0, 137438953776], [], [0, 68719476784, 68719476769, 68719476769, 68719476784, 68719476800, 68719476816], [0, 206158438704], [], [], [], [0], [0, 68719476768, 68719476816], [], [0, 68719476768, 68719476800], [], [], [], [0], [0, 137438953792], [0, 68719476768, 68719476785, 68719476768, 68719476785, 68719476800, 68719476816], [0, 137438953760, 137438953760, 68719476768, 206158434820, 68719476816], [], [], [0, 68719476768, 68719476784], [], [], [], [0], [0, 68719476801], [0, 137438953776], [0, 137438953760, 137438953760, 68719476768, 206158434819, 68719476816], [], [], [], [], [0], [0, 137438953792], [0, 137438953776], [0, 137438953760, 137438953760, 68719476768, 206158434819, 68719476800], [], [], [], [0], [0, 137438953537], [0, 206158438449], [0, 137438953760, 137438953505, 68719476738, 206158434819, 206158434820, 206158450721], [], []]

private def exteriorPlan27_21_1 : List (List Nat) :=
  [[], [], [0], [0, 68719476752, 68719476816], [], [0, 68719476752, 68719476800], [], [], [0, 68719476752, 68719476752, 137438954497, 137438954753], [0, 68719476752, 68719476752, 137438954256, 68719476800, 68719476816], [0, 137438954000, 68719476752, 137438954000, 206158438660, 68719476816], [], [], [0, 68719476752, 68719476784], [], [], [0, 68719476752, 68719476752, 137438954241, 137438954753], [0, 68719476752, 137438953776, 137438954256, 68719476816], [0, 137438954000, 68719476752, 137438954000, 206158438659, 68719476816], [], [], [], [0, 68719476752, 68719476752, 137438954241, 137438954497], [0, 68719476752, 137438953776, 137438954256, 68719476800], [0, 137438954000, 68719476752, 137438954000, 206158438659, 68719476800], [], [], [0, 68719476752, 68719476737, 137438954241, 137438954497, 137438954753], [0, 68719476752, 68719476737, 68719476739, 206158435076, 206158435077], [0, 137438954000, 68719476737, 137438953490, 206158438659, 206158438660, 206158450706], [], [], [], [0, 68719476752, 68719476768], [], [], [0, 68719476752, 68719476752, 137438953985, 137438954753], [0, 68719476752, 68719476752, 68719476768, 137438954256, 68719476816], [], [0, 68719476752, 137438953760, 137438954000, 68719476816], [0, 206158442784], [], [], [], [0, 68719476752, 68719476752, 137438953985, 137438954497], [0, 68719476752, 68719476752, 68719476768, 137438954256, 68719476800], [], [0, 68719476752, 137438953760, 137438954000, 68719476800], [0, 206158442784], [], [], [0, 68719476752, 68719476737, 137438953985, 137438954497, 137438954753], [0, 68719476752, 68719476737, 206158442754, 206158438419, 206158446611, 206158450707], [], [0, 68719476752, 68719476737, 68719476738, 206158434820, 206158434821], [0, 206158442784, 68719476737, 206158442754, 206158430739, 274878169619, 274878235155], [], [], [], [], [0, 68719476752, 68719476752, 137438953985, 137438954241], [0, 68719476752, 137438953776, 68719476768, 137438954256], [], [0, 68719476752, 137438953760, 137438954000, 68719476784]]

private def exteriorPlan27_21_2 : List (List Nat) :=
  [[0, 137438954000, 137438953760, 206158438704, 206158442784], [], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954753], [0, 68719476752, 206158438449, 206158435074, 206158442754, 206158450737], [], [0, 68719476752, 206158442529, 206158442514, 206158442529, 206158450721], [0, 137438954000, 68719476737, 206158430994, 206158430739, 274878108165], [], [], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954497], [0, 68719476752, 206158438449, 206158435074, 206158442754, 206158446641], [], [0, 68719476752, 206158442529, 206158442514, 206158442529, 206158446625], [0, 137438954000, 68719476737, 206158430994, 206158430739, 274878108164], [], [], [0, 68719476752, 137438953985, 137438953985, 137438954241, 137438954497, 137438954753], [0, 68719476752, 206158438449, 206158435074, 206158442754, 206158446641, 206158450737], [], [0, 68719476752, 206158442529, 206158442514, 206158442529, 206158446625, 206158450721], [0, 137438954000, 137438953985, 274878169874, 274878169619, 274878108164, 274878108165]]

private def exteriorPlan27_21 : List (List Nat) := [exteriorPlan27_21_0, exteriorPlan27_21_1, exteriorPlan27_21_2].flatten

private def exteriorPlan28_20_0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [0, 68719476752], [0, 68719476835], [0, 68719476833], [0, 68719476851], [0, 68719476834], [0, 68719476769], [0, 68719476786], [0, 68719476803], [], [], [0, 68719476785], [0, 137438953778], [0, 137438954545], [0, 68719476784], [0, 68719476819], [0, 68719476832], [0, 68719476837], [], [], [0, 68719476768], [], [], [0, 68719476768], [], [], [], [0, 68719476768], [0, 206158454834], [0, 137438954544], [0, 206158438449], [0, 68719476819], [0, 68719476837], [0, 68719476850], [0, 68719476817], [0, 68719476802]]

private def exteriorPlan28_20_1 : List (List Nat) :=
  [[], [], [0, 68719476818], [], [], [], [0, 68719476817], [], [], [0, 68719476817], [], [], [], [0, 137438954065, 137438953810, 137438953811, 68719476757, 137438953814], [0, 206158447441], [0, 206158439729], [0, 206158435632], [0, 206158435680], [0, 206158435616], [0, 206158459473], [0, 68719476802], [0, 68719476852], [], [0, 68719476820], [0, 68719476852], [], [], [], [], [], [0, 68719476816], [], [], [], [0, 68719476816], [], [0, 137438955088], [0, 206158435680], [0, 206158438481], [0, 68719476850], [0, 68719476802], [], [], [], [], [], [0, 68719476816], [], [0, 137438954064], [0, 206158439776], [], [0, 68719476816], [0, 206158456096], [0, 206158459472], [], [], [], [], [0, 137438954064], [0, 206158454865], [], [0, 137438954064], [0, 206158435680], [0, 206158435616]]

private def exteriorPlan28_20_2 : List (List Nat) :=
  [[0, 206158459472], [0, 206158447184], [0, 68719476852], [], [0, 68719476820], [0, 206158459984], [], [], [], [0, 68719476854], [0, 68719476852], [], [0, 68719476820], [0, 206158456645], [], [], [0, 68719476854], [0, 68719476852], [], [0, 68719476820], [0, 206158459984], [], [], [], [], [0, 68719476800], [0, 68719476852], [], [], [], [0, 68719476800], [], [0, 68719476820], [0, 206158435648], [], [0, 68719476800], [0, 206158451264], [0, 68719476852], [], [], [0, 68719476800], [0, 68719476852], [], [], [], [0, 68719476800], [0, 206158450754], [], [0, 68719476800], [0, 206158447184], [0, 206158459984], [], [], [], [0, 68719476800], [0, 206158456640], [], [0, 68719476854], [0, 206158456640], [], [], [0, 68719476800], [0, 206158459909], []]

private def exteriorPlan28_20_3 : List (List Nat) :=
  [[0, 68719476854], [0, 206158459984], [], [], [], [], [], [0, 68719476801], [0, 68719476852], [], [], [], [0, 68719476801], [], [0, 68719476820], [0, 206158451010], [], [0, 68719476801], [0, 206158451265], [0, 68719476852], [], [], [0, 68719476801], [0, 68719476852], [0, 206158435408], [], [], [], [0, 68719476801], [], [], [0, 68719476801], [], [0, 206158456641], [0, 68719476817], [], [0, 68719476801], [0, 206158451265], [], [0, 68719476854], [0, 206158456645], [], [], [0, 68719476801], [], [], [0, 68719476801], [0, 68719476816, 206158456641, 206158456642, 68719476852, 68719476741, 206158456641, 68719476852], [], [0, 68719476801], [0, 206158447184], [0, 206158435408], [], [], [], [], [], [], [0, 68719476800], [], [], [], [], []]

private def exteriorPlan28_20_4 : List (List Nat) :=
  [[0, 137438954048], [0, 206158454849], [0, 68719476837], [0, 206158435360], [0, 206158459456], [0, 206158451008], [], [0, 68719476800], [0, 206158451264], [0, 68719476852], [], [], [], [], [0, 68719476820], [0, 206158451008], [], [0, 68719476820], [0, 206158451008], [], [0, 206158439744], [0, 206158451264], [0, 68719476852], [], [0, 206158450753], [], [], [0, 206158450753], [], [0, 206158446674], [0, 206158447184], [0, 206158459984], [], [], [], [0, 68719476854], [0, 206158456640], [], [0, 68719476854], [0, 206158456640], [], [0, 206158450753], [], [0, 68719476854], [0, 206158459984], [], [], [], [], [], [], [0, 68719476836], [0, 68719476852], [], [], [], [0, 68719476820], [], [0, 68719476820], [0, 206158439505], [], [0, 68719476820], [0, 206158455845], [0, 68719476852]]

private def exteriorPlan28_20_5 : List (List Nat) :=
  [[], [], [0, 68719476836], [0, 68719476852], [0, 206158455888], [], [], [], [0, 137438955364], [], [], [0, 137438955364], [0, 206158460482], [], [0, 137438955364], [0, 206158459941], [0, 206158460485], [], [], [0, 137438955364], [], [], [0, 137438955364], [0, 206158460482], [], [0, 137438955364], [0, 206158447184], [0, 206158460485], [], [], [], [], [], [], [0, 68719476800], [], [], [], [], [], [0, 137438954048], [0, 206158439520], [0, 206158452288], [0, 206158455840], [0, 206158459456], [0, 68719476817], [], [0, 68719476800], [0, 206158451264], [0, 68719476852], [], [], [], [], [0, 68719476820], [0, 206158435648], [], [0, 68719476820], [0, 206158435648], [], [0, 206158439744], [0, 206158451264], [0, 68719476852], []]

private def exteriorPlan28_20_6 : List (List Nat) :=
  [[0, 206158455813], [], [], [0, 206158455813], [], [0, 206158446674], [0, 206158447184], [0, 206158459984], [0, 206158460480], [], [], [], [], [], [], [], [0, 68719476801], [], [], [], [], [], [], [], [], [], [0, 68719476801], [0, 137438954049, 137438953794, 137438953795, 68719476756, 137438953798], [0, 206158442818], [0, 68719476784], [0, 68719476819], [0, 206158435424], [0, 206158452289], [0, 206158435360], [0, 206158459457], [0, 68719476817], [], [0, 68719476801], [0, 206158451265], [0, 68719476852], [], [], [], [], [0, 68719476820], [0, 206158455829], [], [0, 68719476820], [0, 206158451010], [], [], [0, 206158439745], [0, 206158446930], [0, 206158451265], [0, 68719476852], [], [], [], [], [0, 68719476801], [], [0, 68719476816], [0, 206158446928], []]

private def exteriorPlan28_20_7 : List (List Nat) :=
  [[0, 68719476801], [0, 206158447184], [0, 68719476852], [0, 206158435408], [0, 206158460481], [], [], [], [], [], [], [], [], [], [], [], [0, 137438955072], [0, 206158435424], [0, 206158452288], [0, 206158438465], [0, 68719476850], [0, 206158451008], [], [], [], [], [], [0, 137438954048], [0, 206158435424], [0, 206158452288], [0, 206158435360], [0, 206158459456], [0, 206158451008], [], [], [0, 68719476818], [0, 206158451008], [0, 206158451264], [0, 68719476852], [], [], [], [], [0, 68719476820], [0, 206158451008], [], [0, 68719476820], [0, 206158451008], [], [0, 206158439744], [0, 206158451264], [0, 68719476852], [], [0, 206158450753], [], [], [0, 206158450753], [0, 206158435408, 206158435408, 206158439744, 137438954756, 206158450753, 206158455888], [0, 206158459984], [0, 206158460480], [], [], [], []]

private def exteriorPlan28_20_8 : List (List Nat) :=
  [[], [], [], [0, 68719476848], [0, 68719476852], [], [0, 68719476848], [0, 206158451824], [], [], [0, 68719476848], [0, 206158450804], [0, 206158458964], [], [], [], [], [], [], [], [0, 68719476848], [], [], [], [0, 137438954096], [0, 206158440288], [0, 206158452336], [0, 206158456608], [0, 68719476817], [0, 68719476802], [], [], [0, 68719476818], [], [0, 68719476848], [0, 206158451312], [0, 68719476802], [0, 68719476852], [], [0, 68719476820], [0, 206158451824], [], [0, 206158456581], [0, 206158458964], [], [], [], [], [0, 68719476800], [], [], [0, 68719476800], [0, 206158458946], [], [0, 68719476800], [0, 206158451264], [0, 206158458949], [], [], [0, 68719476800], [0, 206158450804], [0, 206158458964], [0, 206158456580], []]

private def exteriorPlan28_20_9 : List (List Nat) :=
  [[], [], [], [], [0, 68719476848], [0, 206158435440], [], [0, 68719476848], [0, 206158435440], [], [], [0, 68719476848], [0, 206158450804], [0, 206158458964], [], [], [], [0, 68719476801], [0, 206158435440], [], [], [], [0, 68719476801], [], [0, 68719476820], [0, 206158451010], [], [0, 68719476801], [0, 206158451265], [0, 206158435440], [], [0, 206158456581], [0, 206158458964], [0, 206158458945], [], [], [], [], [], [], [0, 68719476848], [0, 206158455920], [], [0, 68719476848], [0, 206158451824], [], [], [0, 68719476848], [0, 206158450804], [0, 206158458964], [0, 206158448240], [], [0, 206158458950], [], [0, 206158460480], [], [], [], [0, 274878236516], [0, 206158460480, 206158446674, 137438955268, 274878236516, 206158456580, 137438954503], [0, 206158450804], [0, 206158458964], [], []]

private def exteriorPlan28_20_10 : List (List Nat) :=
  [[], [], [], [0, 68719476848], [0, 206158435440], [], [0, 68719476848], [0, 206158435440], [], [], [0, 68719476848], [0, 206158450804], [0, 206158458964], [0, 206158460481], [0, 206158458945], [], [], [], [], [], [], [], [], [0, 68719476853], [0, 68719476852], [], [0, 137438955348], [], [], [0, 137438955348], [0, 206158452546], [], [0, 206158448466], [0, 206158460196], [], [], [0, 68719476853], [0, 206158448464], [], [0, 137438955348], [0, 206158459984], [], [], [], [], [], [], [0, 68719476853], [0, 206158456657], [0, 68719476802], [], [], [], [0, 206158456658], [0, 206158456613], [0, 206158456657], [0, 68719476802], [0, 68719476852], [0, 206158456660], [0, 206158456656], [], [], [], []]

private def exteriorPlan28_20_11 : List (List Nat) :=
  [[0, 68719476800], [0, 206158452544], [0, 206158460224], [0, 206158460164], [], [], [], [0, 68719476800], [0, 206158452544], [0, 206158460224], [0, 206158460164], [], [], [], [], [], [0, 68719476801], [0, 206158452545], [0, 206158460225], [], [], [0, 68719476801], [0, 206158448464], [0, 206158435408], [], [], [], [0, 68719476801], [0, 206158452545], [0, 206158460225], [0, 206158456656], [], [], [], [], [0, 68719476853], [0, 206158452544], [0, 206158460224], [0, 206158460164], [], [], [], [], [], [0, 68719476800], [], [0, 68719476853], [0, 206158451008], [], [0, 68719476800], [0, 206158451264], [0, 206158452544], [0, 206158460224], [0, 206158460164], [], [], [], [], [], [], [0, 68719476836], [0, 206158455925], [0, 206158460230], []]

private def exteriorPlan28_20_12 : List (List Nat) :=
  [[], [0, 68719476836], [0, 206158448464], [0, 206158455888], [], [0, 206158452580], [], [0, 206158452580], [], [], [0, 206158452580], [], [0, 274877929316], [0, 206158447184], [0, 206158459984], [], [], [], [], [0, 68719476853], [0, 206158452544], [0, 206158460224], [0, 206158460164], [0, 206158460480], [], [], [], [], [], [0, 68719476853], [0, 206158452545], [0, 206158460225], [], [], [0, 68719476853], [0, 206158448464], [0, 206158435408], [0, 206158460481], [], [], [], [], [0, 68719476853], [0, 206158452544], [0, 206158460224], [], [0, 206158460164], [0, 206158460224], [0, 206158460480], [], [], [], [], [], [], [], [], [], [], [0, 68719476853], [0, 206158435696], [0, 68719476802], [], [0, 206158439792]]

private def exteriorPlan28_20_13 : List (List Nat) :=
  [[0, 274878178672], [0, 68719476852], [0, 206158447984], [], [], [], [], [], [], [0, 68719476848], [0, 206158440272], [0, 206158435696], [0, 68719476802], [], [0, 206158458962], [0, 206158447184], [0, 206158448464], [0, 206158447984], [], [], [], [], [], [], [0, 68719476853], [0, 206158435696], [0, 68719476802], [], [0, 206158439792], [0, 274878178672], [0, 68719476852], [0, 206158447984], [], [], [], [0, 206158456581], [], [0, 206158458962], [0, 206158447184], [0, 206158448464], [0, 206158447984], [], [], [0, 206158452484], [0, 206158460164], [0, 206158456580], [], [], [], [], [], [0, 68719476801], [0, 206158435440], [0, 206158447984], [], [], [0, 68719476801], [0, 206158448464], [0, 206158447984], [], [], [], [0, 68719476801], [0, 206158435440]]

private def exteriorPlan28_20_14 : List (List Nat) :=
  [[0, 206158447984], [], [], [0, 68719476801], [0, 206158448464], [0, 206158447984], [], [0, 206158458945], [], [0, 137438953792, 206158458945, 206158452484, 206158452484, 206158456580, 206158458945], [0, 206158456656, 206158458945, 206158460164, 206158450753, 206158456580, 206158458945], [], [], [], [], [], [], [0, 68719476836], [0, 206158455920], [0, 206158447984], [], [], [0, 68719476836], [0, 206158448464], [0, 206158447984], [0, 206158448240], [], [0, 206158458950], [], [], [0, 206158448240], [], [0, 206158447984], [], [0, 206158452544], [0, 206158460224, 206158439744, 206158447984, 206158452544, 206158456640, 206158460224], [], [0, 206158460164], [], [0, 206158460164], [], [], [0, 206158460164], [0, 206158460224, 206158450754, 206158460164, 206158450754, 206158456642, 206158458946], [0, 206158460224, 206158446674, 206158460164, 206158452484, 206158456580, 206158460164], [], [], [], [], [], [], [], [0, 68719476801], [], [0, 68719476853], [0, 206158435696], [], [0, 206158439792], [0, 206158451265], [0, 206158435440], [0, 206158447984], [], [], []]

private def exteriorPlan28_20_15 : List (List Nat) :=
  [[], [0, 68719476801], [], [], [0, 68719476848], [0, 206158447216], [0, 206158446928], [], [0, 68719476801], [0, 206158447184], [0, 206158448464], [0, 206158460225], [], [0, 206158448240], [0, 206158448240, 206158460481, 206158448240, 206158452580, 206158456656, 206158460481], [], [0, 206158458945], [], [0, 206158460480, 206158458945, 206158448240, 274877988981, 206158458950, 206158460480], [0, 206158460480, 206158458945, 206158460164, 206158450753, 206158458950, 206158458945], [], [], [], [], [], [], [], [], [], [0, 68719476849], [0, 68719476852], [], [0, 68719476849], [0, 206158451825], [], [], [0, 68719476849], [0, 68719476852], [], [0, 68719476849], [0, 206158459984], [], [], [], [], [], [], [], [0, 68719476849], [], [], [], [], [], [], [], [], [0, 137438953842], [0, 206158443121], [0, 68719476803], [0, 206158442866], [0, 68719476784], [0, 68719476819], [0, 206158436192]]

private def exteriorPlan28_20_16 : List (List Nat) :=
  [[0, 206158452337], [0, 206158436128], [0, 68719476817], [0, 68719476802], [], [], [0, 68719476818], [0, 206158459218], [0, 68719476802], [0, 68719476852], [], [0, 68719476820], [0, 206158451825], [], [], [], [], [], [0, 68719476816], [0, 206158459216], [0, 68719476802], [], [], [], [0, 68719476849], [0, 206158459472], [0, 206158459216], [0, 206158447184], [0, 68719476852], [], [0, 68719476820], [0, 206158459984], [], [], [], [], [0, 68719476800], [0, 206158436160], [], [0, 68719476849], [0, 206158436160], [], [], [0, 68719476800], [0, 206158459909], [], [0, 68719476849], [0, 206158459984], [], [], [], [0, 68719476800], [0, 206158436160], [], [], [], [0, 68719476800], [], [0, 68719476820], [0, 206158435648], [], [0, 68719476800], [0, 206158451264], [0, 206158436160]]

private def exteriorPlan28_20_17 : List (List Nat) :=
  [[], [], [0, 68719476800], [0, 206158459909], [], [], [], [0, 68719476800], [0, 206158450754], [], [0, 68719476800], [0, 206158447184], [0, 206158459984], [], [], [], [], [], [0, 68719476801], [], [], [0, 68719476801], [0, 206158459202], [], [0, 68719476801], [0, 206158459941], [0, 206158459205], [], [], [0, 68719476801], [], [], [0, 68719476801], [0, 206158459202], [], [0, 68719476801], [0, 206158447184], [0, 206158459205], [0, 206158456596], [0, 206158459200], [], [], [], [], [], [], [0, 68719476849], [], [], [0, 68719476836], [], [0, 206158439537], [0, 68719476817], [], [0, 68719476836], [0, 206158455845], [], [0, 68719476849], [0, 206158451825], [], [], [0, 68719476849], [], []]

private def exteriorPlan28_20_18 : List (List Nat) :=
  [[0, 68719476836], [0, 68719476816, 206158439537, 206158439537, 68719476852, 68719476741, 206158455921, 68719476852], [], [0, 68719476836], [0, 206158447184], [0, 206158455888], [0, 206158448241], [], [], [], [], [0, 68719476849], [0, 206158436160], [], [0, 68719476849], [0, 206158436160], [], [0, 206158455813], [], [0, 68719476849], [0, 206158459984], [0, 206158460480], [], [], [0, 206158459206], [], [], [], [], [], [0, 68719476801], [0, 206158459202], [], [0, 68719476801], [0, 274878370853], [], [], [], [0, 206158448241], [0, 68719476817], [0, 206158459202], [], [], [0, 206158448241], [0, 206158446930], [0, 206158459941], [0, 206158459205], [], [], [], [], [0, 68719476801], [0, 206158459202], [], [0, 68719476801], [0, 206158447184], [], [], [], [0, 68719476816], [0, 206158446928], [0, 206158459202], [], []]

private def exteriorPlan28_20_19 : List (List Nat) :=
  [[0, 206158448241], [0, 206158446928], [0, 206158447184], [0, 206158459205], [0, 206158459200], [], [], [], [], [], [], [], [], [], [], [], [0, 68719476848], [], [], [], [0, 137438954096], [0, 206158454897], [0, 68719476837], [0, 206158436128], [0, 206158451056], [0, 68719476802], [], [], [0, 68719476818], [0, 206158451056], [0, 68719476802], [0, 68719476852], [], [0, 68719476820], [0, 206158451824], [], [0, 206158450801], [0, 206158458964], [], [], [], [], [], [], [], [], [], [], [0, 137438955120], [0, 206158436192], [0, 206158452336], [0, 206158438513], [], [], [], [0, 137438954096], [0, 206158436192], [0, 206158452336], [0, 206158436128], [0, 206158451056], [0, 68719476802], [], [], [0, 68719476818]]

private def exteriorPlan28_20_20 : List (List Nat) :=
  [[0, 206158451056], [0, 68719476802], [0, 68719476852], [], [0, 68719476820], [0, 206158451824], [], [0, 206158450801], [0, 206158458964], [0, 206158446705], [], [0, 206158446960], [], [], [0, 206158459200], [], [], [], [0, 274878236436], [0, 206158459200, 206158450753, 206158446674, 137438955268, 274878236436, 137438954503], [0, 206158450804], [0, 206158458964], [], [], [0, 206158446960], [0, 206158458949], [0, 206158459200, 206158450753, 206158456580, 206158456581, 206158456580, 274878235671], [], [], [], [], [], [], [0, 68719476836], [0, 206158455920], [], [], [], [0, 68719476820], [], [0, 68719476820], [0, 206158451056], [], [0, 68719476820], [0, 206158455845], [0, 206158451824], [], [0, 206158450801], [0, 206158458964], [0, 206158448240], [], [0, 206158458950], [], [], [0, 206158448240], [0, 206158458949], [0, 206158460480, 206158446705, 206158446705, 206158450801, 206158456580, 274878235751], [], [], [0, 206158459206], [], [0, 206158446960], [], [0, 206158446960]]

private def exteriorPlan28_20_21 : List (List Nat) :=
  [[0, 206158446960, 206158435408, 206158446960, 206158459205, 206158455888, 206158458964], [], [0, 206158458950], [], [], [], [0, 206158446960], [], [], [0, 206158446960], [0, 206158459200, 206158436160, 206158439536, 206158446960, 206158456640, 206158459200], [0, 206158459200, 206158436160, 68719476818, 206158446960, 206158456640, 206158459200], [0, 206158458949], [], [], [], [0, 206158459200, 206158450753, 274878236436, 274878370821, 206158456580, 274878370821], [0, 206158459200, 206158450753, 206158446674, 274878236436, 274878370821, 206158456580, 274878370821], [0, 206158450804], [0, 206158459200, 206158450753, 206158458964, 206158458949, 206158455813, 206158458949], [], [], [], [], [], [], [], [], [], [], [], [0, 68719476853], [], [0, 68719476849], [0, 206158440273], [0, 68719476802], [], [], [0, 206158439793], [0, 206158459218], [0, 68719476802], [0, 68719476852], [0, 206158447985], [0, 206158436176], [], [], [], [], [], [], [0, 68719476853], [0, 206158456597], [0, 68719476802], [], [], [0, 206158439793], [0, 206158459218], [0, 68719476802], [0, 68719476852], [0, 206158447985], [0, 206158436176], [], [], []]

private def exteriorPlan28_20_22 : List (List Nat) :=
  [[], [0, 68719476800], [0, 206158436160], [0, 206158460224], [0, 206158460164], [], [], [], [0, 68719476800], [0, 206158436160], [0, 206158460224], [0, 206158460164], [], [], [], [0, 206158452500], [], [0, 206158452500], [], [], [0, 206158452500], [], [0, 68719476801], [0, 206158447184], [0, 206158459984], [0, 206158456596], [], [0, 206158459200], [], [0, 206158459200], [0, 206158459200, 206158436176, 206158460164, 206158452500, 206158456656, 206158459200], [], [], [], [], [], [], [0, 68719476836], [0, 206158455925], [0, 206158447985], [0, 206158436176], [0, 206158448241], [], [], [], [], [], [], [0, 68719476800], [], [0, 68719476853], [], [0, 68719476849], [0, 206158459456], [], [0, 68719476800], [0, 206158451264], [0, 206158436160], [0, 206158460224], [0, 206158460164], [], [0, 206158460480], [0, 206158460480, 206158436176, 206158448241, 206158452580, 206158456656, 206158460480], []]

private def exteriorPlan28_20_23 : List (List Nat) :=
  [[], [0, 206158459206], [], [], [0, 206158452500], [], [0, 206158452500], [], [0, 206158452500], [0, 206158460225, 206158459986, 206158452500, 206158452500, 206158456596, 206158459205], [], [0, 206158452500], [], [], [0, 206158452500], [0, 274878370896, 206158435408, 274878370898, 274877929236, 206158452500, 206158455888, 274878370896], [0, 206158459984], [], [0, 206158459200], [], [0, 206158459200], [], [0, 206158459200, 206158436176, 206158460164, 206158452500, 206158456656, 206158459200], [0, 206158459200, 206158435408, 206158460164, 206158459205, 206158455888, 206158459200], [], [], [], [], [], [], [], [], [], [], [0, 68719476853], [0, 206158451056], [0, 68719476802], [], [0, 206158439792], [0, 274878178672], [0, 68719476852], [0, 206158447984], [], [], [], [0, 206158450801], [], [0, 206158458962], [0, 206158447184], [0, 206158448464], [0, 206158447984], [], [], [], [], [], [], [0, 68719476853], [0, 206158451056], [0, 68719476802], [], [0, 206158439792], [0, 274878178672], [0, 68719476852]]

private def exteriorPlan28_20_24 : List (List Nat) :=
  [[0, 206158447984], [], [], [], [0, 206158450801], [0, 206158436176, 206158436176, 206158439792, 206158450801, 206158456656, 137438954759], [0, 206158448464], [0, 206158447984], [0, 206158446705], [], [0, 206158446960], [], [], [], [0, 206158446960], [], [0, 206158446960], [], [0, 206158452544], [0, 206158459200, 206158436160, 206158439744, 206158446960, 206158452544, 206158459200], [], [0, 206158460164], [], [0, 206158460164], [], [], [0, 206158460164], [0, 206158459200, 206158450753, 206158450754, 206158460164, 206158450754, 206158458946], [0, 206158459200, 206158458945, 206158446674, 206158460164, 206158452484, 206158460164], [], [0, 206158446960, 206158446705, 206158446960, 206158452484, 206158456580, 206158459200], [0, 206158456656, 206158446705, 206158456580, 206158452484, 206158456580, 206158460164], [], [], [], [], [], [], [0, 68719476836], [0, 206158455920], [0, 206158447984], [], [], [0, 68719476836], [0, 206158448464], [0, 206158447984], [0, 206158448240], [], [], [0, 137438955072, 206158446705, 206158446705, 206158452484, 206158458950, 206158458950], [0, 206158436176, 206158446705, 206158446705, 206158450801, 206158458950, 206158460164], [], [0, 206158448240, 206158446705, 206158448240, 206158452484, 206158456580, 206158460480], [0, 206158436176, 206158446705, 206158446705, 206158450801, 206158456580, 206158460164], [], [], [], [0, 206158446960], [0, 206158446960, 206158436176, 206158446960, 206158452500, 206158459206, 206158459206], [], [0, 206158446960], [], [0, 206158446960], [0, 206158446960, 206158435408, 206158446960, 206158452500, 206158455888, 206158458964]]

private def exteriorPlan28_20_25 : List (List Nat) :=
  [[], [], [0, 206158459200, 206158458945, 206158446960, 274878316661, 206158458950, 206158459200], [0, 206158459200, 206158458945, 206158460164, 206158455813, 206158458950, 206158458950], [], [], [0, 206158452484], [], [0, 206158459200, 206158458945, 206158446960, 206158452484, 206158456580, 206158459200], [0, 206158452544, 206158436160, 206158446960, 206158452544, 206158456640, 206158459200], [], [0, 206158446960, 206158450753, 206158452484, 206158452484, 206158456580, 206158460164], [], [0, 206158459200, 206158458945, 206158460164, 206158452484, 206158456580, 206158460164], [], [], [0, 206158452544, 206158450753, 206158452484, 206158452484, 206158456580, 206158460164], [0, 206158452544, 206158450753, 206158450754, 206158450754, 206158456642, 206158458946], [], [0, 206158439744, 206158439745, 206158446674, 206158446674, 206158455890, 206158458962], [], [0, 206158451264, 206158450753, 206158439745, 206158446705, 206158450753, 206158456641, 206158458945], [], [0, 206158459200, 206158458945, 206158458946, 206158446674, 206158450754, 206158456642, 206158458946], [], [0, 206158439744, 206158435648, 206158439744, 206158446928, 206158451008, 206158456640, 206158459200], [], [0, 206158451744, 206158450753, 206158451714, 206158451204, 206158455813, 206158455813, 206158459397], [], [0, 206158455840, 206158435360, 206158439744, 206158447904, 206158451744, 206158455840, 206158459936], [], [0, 206158451744, 206158450753, 206158451714, 206158451204, 343604806149, 206158455813, 206158459397], [0, 481932284960, 481932288065, 481932284930, 482765709395, 481931831060, 343604806149, 481932952070, 483016196435]]

private def exteriorPlan28_20 : List (List Nat) := [exteriorPlan28_20_0, exteriorPlan28_20_1, exteriorPlan28_20_2, exteriorPlan28_20_3, exteriorPlan28_20_4, exteriorPlan28_20_5, exteriorPlan28_20_6, exteriorPlan28_20_7, exteriorPlan28_20_8, exteriorPlan28_20_9, exteriorPlan28_20_10, exteriorPlan28_20_11, exteriorPlan28_20_12, exteriorPlan28_20_13, exteriorPlan28_20_14, exteriorPlan28_20_15, exteriorPlan28_20_16, exteriorPlan28_20_17, exteriorPlan28_20_18, exteriorPlan28_20_19, exteriorPlan28_20_20, exteriorPlan28_20_21, exteriorPlan28_20_22, exteriorPlan28_20_23, exteriorPlan28_20_24, exteriorPlan28_20_25].flatten

private def exteriorPlan28_21_0 : List (List Nat) :=
  [[], [], [], [], [], [0], [], [0], [], [], [], [], [0], [0, 137438953808], [], [0, 68719476801, 68719476816, 68719476832], [0, 137438953808], [], [], [0, 68719476785, 68719476816, 68719476832], [0, 137438953808], [], [0, 68719476785, 68719476801, 68719476816, 68719476832], [0, 137438953808], [], [], [], [0, 68719476769, 68719476816, 68719476832], [0, 137438953808], [], [0, 68719476769, 68719476801, 68719476816, 68719476832], [0, 137438953808], [], [], [0, 68719476769, 68719476785, 68719476816, 68719476832], [0, 137438953808], [], [0, 68719476754, 68719476755, 68719476756, 68719476816, 68719476832], [0, 137438953808], [], [], [0], [], [], [], [], [0], [0, 68719476800, 68719476817, 68719476832], [0, 137438953792], [], [], [0, 68719476785, 68719476800, 68719476832], [0, 68719476785, 68719476800, 68719476817, 68719476832], [0, 137438953792], [], [], [], [0, 68719476769, 68719476800, 68719476832], [0, 68719476769, 68719476800, 68719476817, 68719476832], [0, 137438953792], [], [], [0, 68719476769, 68719476785, 68719476800, 68719476832], [0, 68719476754, 68719476755, 68719476800, 68719476757, 68719476832]]

private def exteriorPlan28_21_1 : List (List Nat) :=
  [[0, 137438953792], [], [], [], [], [], [0], [0, 137438953808], [0, 137438953792], [], [], [0, 68719476785, 68719476800, 68719476816], [0, 137438953808], [0, 137438953792], [], [], [], [0, 68719476769, 68719476800, 68719476816], [0, 137438953808], [0, 137438953792], [], [], [0, 68719476769, 68719476785, 68719476800, 68719476816], [0, 137438953808], [0, 137438953792], [], [], [], [], [0], [0, 137438953808], [0, 137438953792], [], [], [], [0], [0, 137438953824], [0, 137438953808], [0, 137438953792, 137438953792, 206158442816, 68719476800, 206158435333, 68719476832], [], [], [], [], [0], [0, 137438953824], [0, 137438953808], [0, 137438953792, 137438953792, 206158438720, 68719476800, 206158435333, 68719476832], [], [], [], [0, 68719476769, 68719476785, 68719476800, 68719476816, 68719476832], [0, 137438953824], [0, 137438953808, 137438953808, 206158438736, 206158442832, 68719476800, 68719476816, 68719476832], [0, 137438953792, 137438953792, 206158438720, 206158442816, 68719476800, 68719476816, 68719476832], [], [], [], [0], [], [], [], [], [0], [0, 68719476784, 68719476817, 68719476832]]

private def exteriorPlan28_21_2 : List (List Nat) :=
  [[], [0, 68719476784, 68719476801, 68719476832], [0, 68719476784, 68719476801, 68719476817, 68719476832], [0, 137438953776], [], [], [], [0, 68719476769, 68719476784, 68719476832], [0, 68719476769, 68719476784, 68719476817, 68719476832], [], [0, 68719476769, 68719476784, 68719476801, 68719476832], [0, 68719476754, 68719476784, 68719476756, 68719476757, 68719476832], [0, 137438953776], [], [], [], [], [], [0], [0, 137438953808], [], [0, 68719476784, 68719476801, 68719476816], [0, 137438953808], [0, 137438953776], [], [], [], [0, 68719476769, 68719476784, 68719476816], [0, 137438953808], [], [0, 68719476769, 68719476784, 68719476801, 68719476816], [0, 137438953808], [0, 137438953776], [], [], [], [], [0], [0, 137438953808], [], [], [0], [0, 137438953824], [0, 137438953808], [], [0, 137438953776], [0, 137438953776, 137438953776, 68719476784, 206158446896, 206158435077, 68719476832], [], [], [], [], [0], [0, 137438953824], [0, 137438953808], [], [], [0, 68719476769, 68719476784, 68719476801, 68719476816, 68719476832], [0, 137438953824], [0, 137438953808, 137438953808, 206158438736, 68719476784, 206158446928, 68719476816, 68719476832], [0, 137438953776, 137438953776, 206158438704, 68719476784, 274878042885, 274878042886], [], [], [], []]

private def exteriorPlan28_21_3 : List (List Nat) :=
  [[], [], [0], [0, 68719476784, 68719476800, 68719476817], [0, 137438953792], [0, 137438953776], [], [], [], [0, 68719476769, 68719476784, 68719476800], [0, 68719476769, 68719476784, 68719476800, 68719476817], [0, 137438953792], [0, 137438953776], [], [], [], [], [0], [], [0], [0, 137438953824], [0, 137438953792], [], [0, 137438953776], [0, 137438953776, 137438953776, 206158442816, 206158446896, 68719476832], [], [], [], [], [0], [0, 137438953824], [], [0, 68719476769, 68719476784, 68719476800, 68719476817, 68719476832], [0, 137438953824], [0, 137438953792, 137438953792, 206158438720, 206158435331, 68719476800, 68719476832], [0, 137438953776, 137438953776, 206158438704, 68719476784, 274878042884, 274878042886], [], [], [], [], [], [0], [0, 137438953808], [0, 137438953792], [], [0, 137438953776], [0, 137438953776, 137438953776, 206158442816, 206158446896, 68719476816], [], [], [], [], [0], [0, 68719476769, 68719476784, 68719476800, 68719476816, 68719476833], [0, 137438953808], [0, 137438953792, 137438953792, 206158438720, 206158435331, 68719476800, 68719476816], [0, 137438953776, 137438953776, 206158438704, 68719476784, 274878042884, 274878042885], [], [], [], [], [0], [0, 137438953553], [0, 137438953792, 137438953537, 206158442561, 68719476801, 206158450753, 206158454849], []]

private def exteriorPlan28_21_4 : List (List Nat) :=
  [[0, 137438953776, 137438953521, 68719476785, 206158446641, 206158450737, 206158454833], [], [0, 137438953776, 137438953521, 206158442561, 206158446641, 206158450737, 206158454833], [], [0, 137438953776, 137438953521, 206158442561, 206158446641, 206158450737, 206158454833], [], [0, 137438953776, 137438953521, 206158435331, 206158435076, 206158435077, 206158435078], [0, 274878050624, 274878050369, 274878050624, 206158442816, 343601664050, 343602708530, 343603757106], [], [], [], [], [0], [0, 137438953569], [0, 137438953808, 137438953553, 206158438736, 206158442577, 206158446673, 68719476817, 206158454865], [0, 137438953792, 137438953537, 206158431250, 206158435331, 68719476740, 206158435333, 206158435334], [], [0, 137438953776, 137438953521, 206158430994, 68719476739, 206158435076, 206158435077, 206158435078], [0, 137438953776, 137438953521, 206158430994, 274878043139, 274878042884, 274878042885, 274878042886], [], [], [], [], [0], [], [], [], [], [0], [0, 68719476768, 68719476817, 68719476832], [], [0, 68719476768, 68719476801, 68719476832], [0, 68719476768, 68719476801, 68719476817, 68719476832], [], [], [0, 68719476768, 68719476785, 68719476832], [0, 68719476768, 68719476785, 68719476817, 68719476832], [], [0, 68719476768, 68719476785, 68719476801, 68719476832], [0, 68719476768, 68719476755, 68719476756, 68719476757, 68719476832], [0, 137438953760], [], [], [], [], [], [0], [0, 137438953808], [], [0, 68719476768, 68719476801, 68719476816], [0, 137438953808], [], [], [0, 68719476768, 68719476785, 68719476816], [0, 137438953808], [], [0, 68719476768, 68719476785, 68719476801, 68719476816], [0, 137438953808], [0, 137438953760], [], [], [], [], [0]]

private def exteriorPlan28_21_5 : List (List Nat) :=
  [[0, 137438953808], [], [], [0], [0, 137438953824], [0, 137438953808], [], [], [], [0], [0, 137438953824], [0, 137438953808], [], [], [0, 68719476768, 68719476785, 68719476801, 68719476816, 68719476832], [0, 137438953824], [0, 137438953808, 137438953808, 68719476768, 206158442832, 206158446928, 68719476816, 68719476832], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 68719476768, 206158446880, 206158434821, 68719476832], [0, 137438953760, 137438953760, 68719476768, 206158442784, 274878108165, 274878108166], [], [], [], [], [], [], [0], [0, 68719476768, 68719476800, 68719476817], [0, 137438953792], [], [], [0, 68719476768, 68719476785, 68719476800], [0, 68719476768, 68719476785, 68719476800, 68719476817], [0, 137438953792], [0, 137438953760], [], [], [], [], [0], [], [0], [0, 137438953824], [0, 137438953792], [], [], [], [0], [0, 137438953824], [], [0, 68719476768, 68719476785, 68719476800, 68719476817, 68719476832], [0, 137438953824], [0, 137438953792, 137438953792, 206158435330, 206158442816, 68719476800, 68719476832], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 206158438720, 206158446880, 68719476832], [0, 137438953760, 137438953760, 68719476768, 206158442784, 274878108164, 274878108166], [], [], [], []]

private def exteriorPlan28_21_6 : List (List Nat) :=
  [[], [0], [0, 137438953808], [0, 137438953792], [], [], [], [0], [0, 68719476768, 68719476785, 68719476800, 68719476816, 68719476833], [0, 137438953808], [0, 137438953792, 137438953792, 206158435330, 206158442816, 68719476800, 68719476816], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 206158438720, 206158446880, 68719476816], [0, 137438953760, 137438953760, 68719476768, 206158442784, 274878108164, 274878108165], [], [], [], [], [0], [0, 137438953553], [0, 137438953792, 137438953537, 206158438465, 68719476801, 206158450753, 206158454849], [], [], [], [0], [0, 137438953569], [0, 137438953808, 137438953553, 206158438481, 206158442832, 206158446673, 68719476817, 206158454865], [0, 137438953792, 137438953537, 206158435330, 206158431251, 68719476740, 206158435333, 206158435334], [], [], [0, 137438953760, 137438953505, 68719476769, 206158446625, 206158450721, 206158454817], [], [0, 137438953760, 137438953505, 206158438465, 206158446625, 206158450721, 206158454817], [], [0, 137438953760, 137438953505, 206158438465, 206158446625, 206158450721, 206158454817], [], [0, 137438953760, 137438953505, 206158435330, 206158434820, 206158434821, 206158434822], [0, 274878112064, 274878111809, 206158435330, 274878112064, 206158446880, 206158450976, 206158455072], [], [0, 137438953760, 137438953505, 68719476738, 206158430739, 206158434820, 206158434821, 206158434822], [0, 137438953760, 137438953505, 274878108674, 206158430739, 274878108164, 274878108165, 274878108166], [], [], [], [], [], [], [], [0], [0, 68719476768, 68719476784, 68719476817], [], [0, 68719476768, 68719476784, 68719476801], [0, 68719476768, 68719476784, 68719476801, 68719476817], [0, 137438953776], [0, 137438953760], [], [], [], [], [0], [], [0]]

private def exteriorPlan28_21_7 : List (List Nat) :=
  [[0, 137438953824], [], [], [0], [0, 137438953824], [], [0, 68719476768, 68719476784, 68719476801, 68719476817, 68719476832], [0, 137438953824], [], [0, 137438953776], [0, 137438953776, 137438953776, 206158435074, 68719476784, 206158446896, 68719476832], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 68719476768, 206158434819, 206158446880, 68719476832], [], [0, 137438953760, 137438953760, 206158438704, 206158442784, 68719476832], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880, 68719476832], [], [], [], [], [], [0], [0, 137438953808], [], [], [0], [0, 68719476768, 68719476784, 68719476801, 68719476816, 68719476833], [0, 137438953808], [], [0, 137438953776], [0, 137438953776, 137438953776, 206158435074, 68719476784, 206158446896, 68719476816], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 68719476768, 206158434819, 206158446880, 68719476816], [], [0, 137438953760, 137438953760, 206158438704, 206158442784, 68719476816], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880, 68719476816], [], [], [], [], [0], [0, 137438953553], [], [], [0], [0, 137438953569], [0, 137438953808, 137438953553, 206158438481, 206158442577, 206158446928, 68719476817, 206158454865], [], [0, 137438953776, 137438953521, 206158438449, 68719476785, 206158450737, 206158454833], [0, 137438953776, 137438953521, 206158435074, 68719476739, 206158430996, 206158435077, 206158435078], [], [], [0, 137438953760, 137438953505, 68719476769, 206158442529, 206158450721, 206158454817], [0, 137438953760, 137438953505, 68719476738, 206158434819, 206158430740, 206158434821, 206158434822], [], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158450721, 206158454817], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158450721, 206158454817], []]

private def exteriorPlan28_21_8 : List (List Nat) :=
  [[0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434821, 206158434822], [0, 206158435104, 206158435104, 274878050640, 274878112080, 274878239520, 274878305056], [0, 137438953760, 137438953505, 274878173954, 274878173699, 206158430740, 274878173701, 274878173702], [], [], [], [], [], [], [0], [], [0], [0, 68719476768, 68719476784, 68719476800, 68719476817, 68719476833], [0, 137438953792], [], [0, 137438953776], [0, 137438953776, 137438953776, 68719476768, 206158442816, 206158446896], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 206158438720, 68719476784, 206158446880], [], [0, 137438953760, 137438953760, 206158438704, 206158442784, 68719476800], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880], [], [], [], [], [0], [], [0], [0, 137438953569], [0, 137438953792, 137438953537, 206158438465, 206158442561, 68719476801, 206158454849], [], [0, 137438953776, 137438953521, 206158438449, 68719476785, 206158446641, 206158454833], [], [0, 137438953776, 137438953521, 206158438449, 206158442561, 206158446641, 206158454833], [0, 137438953776, 137438953521, 206158435074, 206158435331, 206158435076, 206158430997, 206158454833], [], [], [0, 137438953760, 137438953505, 68719476769, 206158442529, 206158446625, 206158454817], [], [0, 137438953760, 137438953505, 206158438465, 206158442529, 206158446625, 206158454817], [0, 137438953760, 137438953505, 206158435330, 206158434819, 206158434820, 206158430741, 206158454817], [], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158446625, 206158454817], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158430741, 206158454817], [], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158446625, 206158454817], [], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158434822], [0, 206158435104, 206158435104, 274878050624, 274878112064, 274878173984, 274878305056], [0, 137438953760, 137438953505, 274878239490, 274878239235, 274878239236, 206158430741, 274878239238], [], [], [], [], [], [0], [0, 137438953553], [0, 137438953792, 137438953537, 206158438465, 206158442561, 68719476801, 206158450753], []]

private def exteriorPlan28_21_9 : List (List Nat) :=
  [[0, 137438953776, 137438953521, 206158438449, 68719476785, 206158446641, 206158450737], [], [0, 137438953776, 137438953521, 206158438449, 206158442561, 206158446641, 206158450737], [], [0, 137438953776, 137438953521, 206158438449, 206158442561, 206158446641, 206158450737], [0, 137438953776, 137438953521, 206158435074, 206158435331, 206158435076, 206158435077, 206158455088], [], [], [0, 137438953760, 137438953505, 68719476769, 206158442529, 206158446625, 206158450721], [], [0, 137438953760, 137438953505, 206158438465, 206158442529, 206158446625, 206158450721], [], [0, 137438953760, 137438953505, 206158438465, 206158442529, 206158446625, 206158450721], [0, 137438953760, 137438953505, 206158435330, 206158434819, 206158434820, 206158434821, 206158455072], [], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158446625, 206158450721], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158446625, 206158450721], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158434821, 206158455072], [], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158446625, 206158450721], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158434821, 206158455072], [], [], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158434821], [0, 206158435104, 206158435104, 274878050624, 274878112064, 274878173984, 274878239520], [0, 137438953760, 137438953505, 274878305026, 274878304771, 274878304772, 274878304773, 206158430742], [], [], [], [], [0], [0, 137438953553], [0, 137438953792, 137438953537, 206158438465, 206158442561, 68719476801, 206158450753, 206158454849], [], [0, 137438953776, 137438953521, 206158438449, 68719476785, 206158446641, 206158450737, 206158454833], [0, 137438953776, 137438953521, 206158435074, 206158435331, 206158435076, 206158435077, 206158435078], [], [], [0, 137438953760, 137438953505, 68719476769, 206158442529, 206158446625, 206158450721, 206158454817], [0, 137438953760, 137438953505, 206158435330, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 137438953760, 137438953505, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 137438953760, 137438953505, 274878108674, 274878043139, 274878108164, 274878108165, 274878108166], [], [0, 274878173984, 274878169889, 274878173954, 274878173699, 274877985284, 343602708530, 343603757106], [0, 274877989424, 274877923889, 274877988914, 274877989379, 274877985284, 274877985285, 343603757616], [], [], [], [], [], [0], [], [], [0, 68719476752], [0, 137438954256]]

private def exteriorPlan28_21_10 : List (List Nat) :=
  [[0, 137438954000], [], [], [], [0, 68719476752], [0, 137438954256], [0, 137438954000], [], [], [], [], [0, 68719476752], [0, 137438953808], [], [0, 68719476752, 68719476752, 137438954512, 137438954753, 137438955009], [0, 68719476752, 137438953808, 206158446928, 137438954768, 68719476832], [], [], [0, 68719476752, 68719476752, 137438954256, 137438954753, 137438955009], [0, 68719476752, 137438953808, 206158442832, 137438954768, 68719476832], [], [], [0, 68719476752, 68719476752, 137438954256, 137438954512, 68719476816, 68719476832], [0, 68719476752, 137438953824, 206158442848, 206158446944, 68719476816, 137438955024], [0, 137438954256, 137438953808, 206158442832, 206158446928, 137438954768, 68719476832], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954753, 137438955009], [0, 68719476752, 137438953808, 206158438736, 137438954768, 68719476832], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954512, 68719476816, 68719476832], [0, 68719476752, 137438953824, 206158438752, 206158446944, 68719476816, 137438955024], [0, 137438954000, 137438953808, 206158438736, 206158446928, 137438954768, 68719476832], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954256, 68719476816, 68719476832], [0, 68719476752, 137438953824, 206158438752, 206158442848, 68719476816, 137438955024], [0, 137438954000, 137438953808, 206158438736, 206158442832, 137438954768, 68719476832], [], [0, 137438954000, 68719476752, 137438954000, 137438954256, 137438954512, 68719476816, 68719476832], [0, 137438954000, 137438953808, 206158438736, 206158442832, 206158446928, 137438954768, 68719476832], [], [], [], [], [0, 68719476752], [0, 137438954256], [0, 137438954000], [], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438954497, 137438954768, 137438955009], [], [0, 137438953792], [0, 68719476752, 137438953792, 137438954512, 206158451008, 68719476832], [], [], [0, 68719476752, 68719476752, 137438954256, 137438954497, 137438955009], []]

private def exteriorPlan28_21_11 : List (List Nat) :=
  [[0, 68719476752, 68719476752, 137438954256, 68719476800, 137438954768, 68719476832], [0, 68719476752, 137438953824, 206158442848, 68719476800, 206158451040, 137438955024], [0, 137438954256, 137438953792, 206158442816, 137438954512, 274878108678], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954497, 137438955009], [], [0, 68719476752, 68719476752, 137438954000, 68719476800, 137438954768, 68719476832], [0, 68719476752, 137438953824, 206158438752, 68719476800, 206158451040, 137438955024], [0, 137438954000, 137438953792, 206158438720, 137438954512, 274878043142], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954256, 68719476800, 68719476832], [0, 68719476752, 137438953824, 206158438752, 206158442848, 68719476800, 137438955024], [0, 137438954000, 68719476752, 137438954000, 137438954256, 68719476800, 137438954768, 68719476832], [0, 137438954000, 137438953792, 206158438720, 206158442816, 137438954512, 68719476832], [], [], [], [], [], [0, 68719476752], [0, 137438953808], [], [0, 137438953792], [0, 68719476752, 137438953792, 206158446928, 206158451008], [], [], [0, 68719476752, 68719476752, 137438954256, 137438954497, 137438954753], [0, 68719476752, 137438953808, 206158442832, 68719476800, 137438954768], [0, 137438954256, 137438953792, 206158442816, 137438954512, 274878108677], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954497, 137438954753], [0, 68719476752, 137438953808, 206158438736, 68719476800, 137438954768], [0, 137438954000, 137438953792, 206158438720, 137438954512, 274878043141], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954256, 68719476800, 68719476816], [0, 68719476752, 68719476752, 137438954000, 137438954256, 68719476800, 68719476816, 137438955024], [0, 137438954000, 137438953808, 206158438736, 206158442832, 68719476800, 137438954768], [0, 137438954000, 137438953792, 206158438720, 206158442816, 137438954512, 68719476816], [], [], [], [], [0, 68719476737], [0, 137438953808, 68719476737, 206158446673, 137438954753, 206158454865], [], [0, 137438953792, 68719476737, 137438954497, 206158450753, 206158454849], [], [0, 137438953792, 68719476737, 206158446673, 206158450753, 206158454849], [], [], [0, 68719476752, 68719476737, 206158435588, 206158435333, 206158435334], [0, 274878054736], [0, 68719476752, 68719476737, 68719476786, 68719476771, 206158435588, 206158435333, 206158435334], [], [], [0, 68719476752, 68719476737, 68719476785, 137438954497, 137438954753, 137438955009]]

private def exteriorPlan28_21_12 : List (List Nat) :=
  [[], [0, 137438953808, 68719476737, 206158442832, 206158446673, 137438954753, 206158454865], [0, 68719476752, 68719476737, 206158431507, 206158435588, 206158435845, 206158435590], [], [], [0, 137438953792, 68719476737, 206158442816, 137438954497, 206158450753, 206158454849], [0, 68719476752, 68719476737, 206158431251, 206158435844, 206158435333, 206158435334], [], [0, 68719476752, 68719476737, 206158431251, 206158435588, 206158435333, 206158435334], [], [0, 206158442816, 68719476737, 206158431251, 274878170387, 274878235667, 274878301203], [0, 206158439184, 68719476737, 274878050624, 206158442816, 343601598770, 343602643250, 343603691826], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954497, 137438954753, 137438955009], [], [0, 137438953808, 68719476737, 206158438736, 206158446673, 137438954753, 206158454865], [0, 68719476752, 68719476737, 206158431506, 206158435588, 206158435845, 206158435590], [], [], [0, 137438953792, 68719476737, 206158438720, 137438954497, 206158450753, 206158454849], [0, 68719476752, 68719476737, 206158431250, 206158435844, 206158435333, 206158435334], [], [0, 68719476752, 68719476737, 206158431250, 206158435588, 206158435333, 206158435334], [], [0, 206158438720, 68719476737, 206158431250, 274878170386, 274878235666, 274878301202], [0, 206158443024, 68719476737, 206158431250, 274878112064, 343601598755, 343602643235, 343603691811], [], [], [], [0, 68719476752, 68719476737, 68719476769, 68719476785, 137438954497, 137438954753, 137438955009], [0, 68719476752, 68719476737, 206158431762, 206158431763, 206158435844, 206158435845], [0, 137438954000, 68719476737, 206158431506, 206158431507, 274878043396, 68719476741, 274878043398], [], [0, 137438954000, 68719476737, 206158431250, 206158431251, 68719476740, 274878043141, 274878043142], [0, 137438954000, 68719476737, 206158431250, 206158431251, 274878043396, 274878043141, 274878043142], [], [], [], [], [], [0, 68719476752], [0, 137438953776], [0, 137438954000], [], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438954241, 137438954768, 137438955009], [], [0, 68719476752, 68719476752, 137438954241, 137438954512, 137438955009], [], [0, 68719476752, 68719476752, 68719476784, 137438954512, 137438954768, 68719476832], [0, 68719476752, 137438953824, 68719476784, 206158446944, 206158451040, 137438955024], [], [], [0, 137438953776], [0, 68719476752, 137438953776, 137438954256, 206158450992, 68719476832], [0, 137438954512, 137438953776, 137438954256, 206158446896, 274878173958], [], [], []]

private def exteriorPlan28_21_13 : List (List Nat) :=
  [[0, 68719476752, 68719476752, 137438954000, 137438954241, 137438955009], [], [0, 68719476752, 68719476752, 137438954000, 68719476784, 137438954768, 68719476832], [0, 68719476752, 137438953824, 206158438752, 68719476784, 206158451040, 137438955024], [], [], [0, 68719476752, 68719476752, 137438954000, 68719476784, 137438954512, 68719476832], [0, 68719476752, 137438953824, 206158438752, 68719476784, 206158446944, 137438955024], [0, 137438954000, 68719476752, 137438954000, 68719476784, 137438954512, 137438954768, 68719476832], [], [0, 137438954000, 137438953776, 206158438704, 137438954256, 274878042886], [0, 137438954000, 137438953776, 206158438704, 137438954256, 206158446896, 68719476832], [], [], [], [], [], [0, 68719476752], [0, 137438953808], [], [0, 68719476752, 68719476752, 137438954241, 137438954512, 137438954753], [0, 68719476752, 137438953808, 68719476784, 206158446928, 137438954768], [], [], [0, 137438953776], [0, 68719476752, 137438953776, 206158442832, 206158450992], [0, 137438954512, 137438953776, 137438954256, 206158446896, 274878173957], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954241, 137438954753], [0, 68719476752, 137438953808, 206158438736, 68719476784, 137438954768], [], [], [0, 68719476752, 68719476752, 137438954000, 68719476784, 137438954512, 68719476816], [0, 68719476752, 68719476752, 137438954000, 68719476784, 137438954512, 68719476816, 137438955024], [0, 137438954000, 137438953808, 206158438736, 68719476784, 206158446928, 137438954768], [], [0, 137438954000, 137438953776, 206158438704, 137438954256, 274878042885], [0, 137438954000, 137438953776, 206158438704, 137438954256, 206158446896, 68719476816], [], [], [], [], [0, 68719476737], [0, 137438953808, 68719476737, 206158442577, 137438954753, 206158454865], [], [0, 68719476752, 68719476737, 137438954241, 68719476801, 137438954753, 137438955009], [], [0, 137438953808, 68719476737, 206158442577, 206158446928, 137438954753, 206158454865], [0, 68719476752, 68719476737, 206158435587, 206158431508, 206158435845, 206158435590], [], [], [0, 137438953776, 68719476737, 137438954241, 206158450737, 206158454833], [], [0, 137438953776, 68719476737, 206158442577, 206158450737, 206158454833], [], [], [0, 68719476752, 68719476737, 206158435587, 206158435077, 206158435078], [0, 68719476752, 68719476737, 68719476802, 206158435587, 68719476802, 206158435077, 206158455088], [0, 206158439184, 206158439169, 274878050640, 206158442832, 343602716722, 343603761202], [], [], [0, 137438953776, 68719476737, 137438954241, 206158446896, 206158450737, 206158454833]]

private def exteriorPlan28_21_14 : List (List Nat) :=
  [[0, 68719476752, 68719476737, 206158435843, 206158430996, 206158435077, 206158435078], [], [0, 68719476752, 68719476737, 206158435587, 206158430996, 206158435077, 206158435078], [], [0, 137438954256, 68719476737, 274878174467, 206158430996, 274878173957, 274878173958], [0, 206158439184, 206158439169, 274878050640, 206158442832, 343601664050, 343602716722, 343603761202], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 137438954753, 137438955009], [], [0, 137438953808, 68719476737, 206158438736, 206158442577, 137438954753, 206158454865], [0, 68719476752, 68719476737, 206158431506, 206158435587, 206158435845, 206158435590], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 68719476801, 137438954753, 137438955009], [0, 68719476752, 68719476737, 206158431762, 206158435843, 206158431764, 206158435845], [0, 137438954000, 68719476737, 206158431506, 274878043395, 206158431508, 68719476741, 274878043398], [], [], [], [0, 137438953776, 68719476737, 206158438704, 137438954241, 206158450737, 206158454833], [0, 68719476752, 68719476737, 206158430994, 206158435843, 206158435077, 206158435078], [], [0, 68719476752, 68719476737, 206158430994, 206158435587, 206158435077, 206158435078], [], [0, 206158438704, 68719476737, 206158430994, 274878104850, 274878235410, 274878300946], [0, 274878050640, 206158434864, 274878050640, 274878112080, 274878239280, 274878304816], [], [0, 137438954000, 68719476737, 206158430994, 68719476739, 206158430996, 274878042885, 274878042886], [0, 137438954000, 68719476737, 206158430994, 274878043395, 206158430996, 274878042885, 274878042886], [], [], [], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438954241, 137438954497, 137438954768], [], [0, 137438953792], [0, 68719476752, 137438953792, 68719476784, 137438954512, 206158451008], [], [], [0, 137438953776], [0, 68719476752, 137438953776, 137438954256, 68719476800, 206158450992], [], [0, 68719476752, 137438953776, 206158442816, 206158446896], [0, 137438954768, 137438953776, 206158442816, 206158446896, 206158450992], [], [], [], [0, 68719476752, 68719476752, 137438954000, 137438954241, 137438954497], [], [0, 68719476752, 68719476752, 137438954000, 68719476784, 68719476800, 137438954768], [0, 68719476752, 68719476752, 137438954000, 68719476784, 68719476800, 137438954768, 137438955024], [0, 137438954000, 137438953792, 206158438720, 274878043139, 137438954512], [], [0, 137438954000, 137438953776, 206158438704, 137438954256, 274878042884], [0, 137438954000, 137438953776, 206158438704, 206158442816, 206158446896], [], [], [], []]

private def exteriorPlan28_21_15 : List (List Nat) :=
  [[0, 68719476737], [0, 68719476752, 68719476737, 137438954241, 137438954497, 68719476817, 137438955009], [], [0, 137438953792, 68719476737, 206158442561, 137438954497, 206158454849], [], [0, 137438953792, 68719476737, 206158442561, 137438954497, 206158451008, 206158454849], [0, 68719476752, 68719476737, 206158435331, 206158435844, 206158431253, 206158435334], [], [], [0, 137438953776, 68719476737, 137438954241, 206158446641, 206158454833], [], [0, 137438953776, 68719476737, 137438954241, 206158446641, 206158450992, 206158454833], [0, 68719476752, 68719476737, 206158435843, 206158435076, 206158430997, 206158435078], [], [], [0, 137438953776, 68719476737, 206158442561, 206158446641, 206158454833], [], [], [0, 68719476752, 68719476737, 206158435331, 206158435076, 206158435078], [0, 274878054704], [0, 206158439184, 206158439169, 274878050624, 206158442816, 343601668146, 343603757106], [], [0, 68719476752, 68719476737, 206158435331, 206158435076, 206158430997, 206158435078], [], [0, 137438954256, 68719476737, 274878239747, 274878239492, 206158430997, 274878239494], [0, 206158439184, 206158439169, 274878050624, 206158442816, 343601668146, 343602708530, 343603757106], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 137438954497, 137438955009], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 137438954497, 68719476817, 137438955009], [0, 68719476752, 68719476737, 206158431762, 206158435843, 206158435844, 206158431765], [], [], [0, 137438953792, 68719476737, 206158438720, 206158442561, 137438954497, 206158454849], [0, 68719476752, 68719476737, 206158431250, 206158435331, 206158435844, 206158435334], [0, 137438954000, 68719476737, 206158431250, 274878043139, 68719476740, 206158431253, 274878043142], [], [], [], [0, 137438953776, 68719476737, 206158438704, 137438954241, 206158446641, 206158454833], [0, 68719476752, 68719476737, 206158430994, 206158435843, 206158435076, 206158435078], [0, 137438954000, 68719476737, 206158430994, 68719476739, 274878042884, 206158430997, 274878042886], [], [], [0, 68719476752, 68719476737, 206158430994, 206158435331, 206158435076, 206158435078], [], [0, 206158438704, 68719476737, 206158430994, 274878104594, 274878169874, 274878300946], [0, 274878050624, 206158434864, 274878050624, 274878112064, 274878173744, 274878304816], [0, 137438954000, 68719476737, 206158430994, 274878043139, 274878042884, 206158430997, 274878042886], [], [], [], [], [], [0, 68719476737], [0, 137438953808, 68719476737, 206158442577, 206158446673, 137438954753], [], [0, 137438953792, 68719476737, 206158442561, 137438954497, 206158450753], [], [0, 137438953792, 68719476737, 206158442561, 206158446673, 206158450753], [0, 68719476752, 68719476737, 206158435331, 206158435588, 206158435333, 206158431254], []]

private def exteriorPlan28_21_16 : List (List Nat) :=
  [[], [0, 137438953776, 68719476737, 137438954241, 206158446641, 206158450737], [], [0, 137438953776, 68719476737, 206158442577, 206158446641, 206158450737], [0, 68719476752, 68719476737, 206158435587, 206158435076, 206158435077, 206158430998], [], [], [0, 137438953776, 68719476737, 206158442561, 206158446641, 206158450737], [0, 68719476752, 68719476737, 206158435331, 206158435076, 206158435077, 206158430998], [], [], [], [0, 68719476752, 68719476737, 206158435331, 206158435076, 206158435077], [0, 274878054704], [0, 206158439184, 206158439169, 274878050624, 206158442816, 343601664050, 343602708530], [], [0, 137438954256, 68719476737, 274878305283, 274878305028, 274878305029, 206158430998], [0, 206158439184, 206158439169, 274878050624, 206158442816, 343601664050, 343602708530, 343603757106], [], [], [], [0, 68719476752, 68719476737, 68719476769, 137438954241, 137438954497, 137438954753], [], [0, 137438953808, 68719476737, 206158438736, 206158442577, 206158446673, 137438954753], [0, 68719476752, 68719476737, 206158431506, 206158435587, 206158435588, 68719476741, 206158455120], [], [], [0, 137438953792, 68719476737, 206158438720, 206158442561, 137438954497, 206158450753], [0, 68719476752, 68719476737, 206158431250, 206158435331, 68719476740, 206158435333, 206158455104], [], [0, 68719476752, 68719476737, 206158431250, 206158435331, 206158435588, 206158435333], [0, 137438954000, 68719476737, 206158431250, 274878043139, 274878043396, 274878043141, 206158455104], [], [], [], [0, 137438953776, 68719476737, 206158438704, 137438954241, 206158446641, 206158450737], [0, 68719476752, 68719476737, 206158430994, 68719476739, 206158435076, 206158435077, 206158455088], [], [0, 68719476752, 68719476737, 206158430994, 206158435587, 206158435076, 206158435077], [0, 137438954000, 68719476737, 206158430994, 274878043395, 274878042884, 274878042885, 206158455088], [], [], [0, 68719476752, 68719476737, 206158430994, 206158435331, 206158435076, 206158435077], [0, 137438954000, 68719476737, 206158430994, 274878043139, 274878042884, 274878042885, 206158455088], [], [], [0, 206158438704, 68719476737, 206158430994, 274878104594, 274878169874, 274878235410], [0, 274878050624, 206158434864, 274878050624, 274878112064, 274878173744, 274878239280], [0, 137438954000, 68719476737, 206158430994, 274878043139, 274878042884, 274878042885, 206158430998], [], [], [], [0, 68719476752, 137438954241, 137438954241, 137438954497, 137438954753, 137438955009], [], [0, 137438953792, 137438954241, 206158442561, 137438954497, 206158450753, 206158454849], [], [0, 137438953792, 137438954241, 206158442561, 206158446673, 206158450753, 206158454849], [], [0, 68719476752, 206158442561, 206158435331, 274878174467, 274878239747, 274878305283], [0, 68719476752, 206158439169, 274878050369, 206158442561, 343601664050, 343602708530, 343603757106], [], [], [0, 137438953776, 137438954497, 137438954241, 206158446641, 206158450737, 206158454833], []]

private def exteriorPlan28_21_17 : List (List Nat) :=
  [[0, 137438953776, 137438954497, 206158442577, 206158446641, 206158450737, 206158454833], [], [0, 68719476752, 137438954241, 206158435587, 206158435076, 206158435077, 206158435078], [0, 206158439184, 206158439169, 274878050385, 206158442577, 343601598770, 343602716722, 343603761202], [], [], [0, 137438953776, 137438954753, 206158442561, 206158446641, 206158450737, 206158454833], [], [0, 68719476752, 137438954241, 206158435331, 206158435076, 206158435077, 206158435078], [0, 206158439184, 206158439169, 274878050369, 206158442561, 343601668146, 343602643250, 343603757106], [], [], [0, 68719476752, 137438954241, 206158435331, 206158435076, 206158435077, 206158435078], [0, 206158439184, 206158439169, 274878050369, 206158442561, 343601664050, 343602708530, 343603691826], [], [], [0, 137438954256, 137438954241, 274878174467, 274878108932, 274878173957, 274878173958], [0, 274877919554], [0, 206158439184, 206158439169, 274877988914, 343601664050, 343602708530, 343603757106], [], [], [], [0, 68719476752, 137438954241, 68719476769, 137438954241, 137438954497, 137438954753, 137438955009], [0, 68719476752, 137438954241, 274878104850, 206158435587, 206158435588, 137438953733, 206158435590], [], [0, 68719476752, 137438954241, 274878104594, 206158435331, 137438953732, 206158435333, 206158435334], [0, 137438954000, 137438954241, 274878104594, 274878043139, 274878043396, 274878043141, 274878043142], [], [], [0, 68719476752, 137438954497, 274878169874, 137438953731, 206158435076, 206158435077, 206158435078], [0, 137438954000, 137438954497, 274878169874, 274878043395, 274878042884, 274878042885, 274878042886], [], [0, 137438954000, 137438954753, 274878235410, 274878043139, 274878042884, 274878042885, 274878042886], [], [0, 137438954000, 137438955009, 274878300946, 274878043139, 274878042884, 274878042885, 274878042886], [], [0, 206158438704, 137438954241, 274878104594, 274878104594, 274878169874, 274878235410, 274878300946], [0, 274878050624, 274878050369, 343602708530, 274878043139, 274878050564, 274878050565, 343603757106], [], [], [], [], [], [], [0, 68719476752], [0, 137438954256], [], [0, 137438953760], [0, 137438954256], [], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438953985, 137438954768, 137438955009], [], [0, 68719476752, 68719476752, 137438953985, 137438954512, 137438955009], [], [0, 68719476752, 68719476752, 68719476768, 137438954512, 137438954768, 68719476832], [0, 68719476752, 137438953824, 68719476768, 206158446944, 206158451040, 137438955024], [], [], [0, 68719476752, 68719476752, 137438953985, 137438954256, 137438955009], []]

private def exteriorPlan28_21_18 : List (List Nat) :=
  [[0, 68719476752, 68719476752, 68719476768, 137438954256, 137438954768, 68719476832], [0, 68719476752, 137438953824, 68719476768, 206158442848, 206158451040, 137438955024], [], [], [0, 68719476752, 68719476752, 68719476768, 137438954256, 137438954512, 68719476832], [0, 68719476752, 137438953824, 68719476768, 206158442848, 206158446944, 137438955024], [0, 137438954256, 68719476752, 68719476768, 137438954256, 137438954512, 137438954768, 68719476832], [], [], [], [0, 137438953760], [0, 68719476752, 137438953760, 137438954000, 206158450976, 68719476832], [0, 137438954512, 137438953760, 137438954000, 206158446880, 274878173702], [], [0, 137438954256, 137438953760, 137438954000, 206158442784, 274878108166], [0, 137438954256, 137438953760, 137438954000, 206158442784, 206158446880, 68719476832], [], [], [], [], [], [0, 68719476752], [0, 137438953808], [], [0, 68719476752, 68719476752, 137438953985, 137438954512, 137438954753], [0, 68719476752, 137438953808, 68719476768, 206158446928, 137438954768], [], [], [0, 68719476752, 68719476752, 137438953985, 137438954256, 137438954753], [0, 68719476752, 137438953808, 68719476768, 206158442832, 137438954768], [], [], [0, 68719476752, 68719476752, 68719476768, 137438954256, 137438954512, 68719476816], [0, 68719476752, 68719476752, 68719476768, 137438954256, 137438954512, 68719476816, 137438955024], [0, 137438954256, 137438953808, 68719476768, 206158442832, 206158446928, 137438954768], [], [], [], [0, 137438953760], [0, 68719476752, 137438953760, 206158438736, 206158450976], [0, 137438954512, 137438953760, 137438954000, 206158446880, 274878173701], [], [0, 137438954256, 137438953760, 137438954000, 206158442784, 274878108165], [0, 137438954256, 137438953760, 137438954000, 206158442784, 206158446880, 68719476816], [], [], [], [], [0, 68719476737], [0, 137438953808, 68719476737, 206158438481, 137438954753, 206158454865], [], [0, 68719476752, 68719476737, 137438953985, 68719476801, 137438954753, 137438955009], [], [0, 137438953808, 68719476737, 206158438481, 206158446928, 137438954753, 206158454865], [0, 68719476752, 68719476737, 206158435586, 206158431508, 206158435845, 206158435590], [], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 137438954753, 137438955009], [], [0, 137438953808, 68719476737, 206158438481, 206158442832, 137438954753, 206158454865], [0, 68719476752, 68719476737, 206158435586, 206158431507, 206158435845, 206158435590], [], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 68719476801, 137438954753, 137438955009]]

private def exteriorPlan28_21_19 : List (List Nat) :=
  [[0, 68719476752, 68719476737, 206158435842, 206158431763, 206158431764, 206158435845], [0, 137438954256, 68719476737, 274878108930, 206158431507, 206158431508, 68719476741, 274878108934], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158450721, 206158454817], [], [0, 137438953760, 68719476737, 206158438481, 206158450721, 206158454817], [], [], [0, 206158438736, 206158438481, 206158435586, 274878240258, 274878305538], [0, 206158447120, 206158447105, 206158438736, 274878177616, 206158450976, 206158455072], [0, 206158443024, 206158443009, 206158435586, 274878112080, 206158450976, 206158455072], [], [], [0, 137438953760, 68719476737, 137438953985, 206158446880, 206158450721, 206158454817], [0, 68719476752, 68719476737, 206158435842, 206158430740, 206158434821, 206158434822], [], [0, 68719476752, 68719476737, 206158435586, 206158430740, 206158434821, 206158434822], [], [0, 137438954000, 68719476737, 274878174466, 206158430740, 274878173701, 274878173702], [0, 206158443024, 206158443009, 274878174466, 274878112080, 206158446880, 206158450976, 206158455072], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442784, 206158450721, 206158454817], [0, 68719476752, 68719476737, 206158435842, 206158430739, 206158434821, 206158434822], [], [0, 68719476752, 68719476737, 206158435586, 206158430739, 206158434821, 206158434822], [], [0, 206158442784, 68719476737, 206158442754, 206158430739, 274878235155, 274878300691], [0, 274878112080, 206158435104, 274878050640, 274878112080, 274878239520, 274878305056], [], [0, 137438954256, 68719476737, 68719476738, 206158430739, 206158430740, 274878108165, 274878108166], [0, 137438954256, 68719476737, 274878108930, 206158430739, 206158430740, 274878108165, 274878108166], [], [], [], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438953985, 137438954497, 137438954768], [], [0, 137438953792], [0, 68719476752, 137438953792, 68719476768, 137438954512, 206158451008], [], [], [0, 68719476752, 68719476752, 137438953985, 137438954256, 137438954497], [], [0, 68719476752, 68719476752, 68719476768, 137438954256, 68719476800, 137438954768], [0, 68719476752, 68719476752, 68719476768, 137438954256, 68719476800, 137438954768, 137438955024], [0, 137438954256, 137438953792, 274878108674, 206158442816, 137438954512], [], [], [], [0, 137438953760], [0, 68719476752, 137438953760, 137438954000, 68719476800, 206158450976], [], [0, 68719476752, 137438953760, 206158438720, 206158446880], [0, 137438954768, 137438953760, 206158438720, 206158446880, 206158450976], [], [0, 137438954256, 137438953760, 137438954000, 206158442784, 274878108164], [0, 137438954256, 137438953760, 206158438720, 206158442784, 206158446880]]

private def exteriorPlan28_21_20 : List (List Nat) :=
  [[], [], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954497, 68719476817, 137438955009], [], [0, 137438953792, 68719476737, 206158438465, 137438954497, 206158454849], [], [0, 137438953792, 68719476737, 206158438465, 137438954497, 206158451008, 206158454849], [0, 68719476752, 68719476737, 206158435330, 206158435844, 206158431253, 206158435334], [], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 137438954497, 137438955009], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 137438954497, 68719476817, 137438955009], [0, 68719476752, 68719476737, 206158435842, 206158431763, 206158435844, 206158431765], [], [], [0, 137438953792, 68719476737, 206158438465, 206158442816, 137438954497, 206158454849], [0, 68719476752, 68719476737, 206158435330, 206158431251, 206158435844, 206158435334], [0, 137438954256, 68719476737, 274878108674, 206158431251, 68719476740, 206158431253, 274878108678], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158446625, 206158454817], [], [0, 137438953760, 68719476737, 137438953985, 206158446625, 206158450976, 206158454817], [0, 68719476752, 68719476737, 206158435842, 206158434820, 206158430741, 206158434822], [], [], [0, 137438953760, 68719476737, 206158438465, 206158446625, 206158454817], [], [], [0, 206158438720, 206158438465, 206158435330, 274878174722, 274878305282], [0, 206158435360, 206158435360, 274878054752, 274878177632, 274878305312], [0, 206158443024, 206158443009, 206158435330, 274878112064, 206158446880, 206158455072], [], [0, 68719476752, 68719476737, 206158435330, 206158434820, 206158430741, 206158434822], [], [0, 137438954000, 68719476737, 274878239746, 274878239236, 206158430741, 274878239238], [0, 206158443024, 206158443009, 274878239746, 274878112064, 206158446880, 206158450976, 206158455072], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442784, 206158446625, 206158454817], [0, 68719476752, 68719476737, 206158435842, 206158430739, 206158434820, 206158434822], [0, 137438954256, 68719476737, 68719476738, 206158430739, 274878108164, 206158430741, 274878108166], [], [], [0, 68719476752, 68719476737, 206158435330, 206158430739, 206158434820, 206158434822], [], [0, 206158442784, 68719476737, 206158442754, 206158430739, 274878169619, 274878300691], [0, 274878112064, 206158435104, 274878050624, 274878112064, 274878173984, 274878305056], [0, 137438954256, 68719476737, 274878108674, 206158430739, 274878108164, 206158430741, 274878108166], [], [], [], [], [], [0, 68719476737], [0, 137438953808, 68719476737, 206158438481, 206158446673, 137438954753], [], [0, 137438953792, 68719476737, 206158438465, 137438954497, 206158450753]]

private def exteriorPlan28_21_21 : List (List Nat) :=
  [[], [0, 137438953792, 68719476737, 206158438465, 206158446673, 206158450753], [0, 68719476752, 68719476737, 206158435330, 206158435588, 206158435333, 206158431254], [], [], [0, 68719476752, 68719476737, 137438953985, 68719476785, 137438954497, 137438954753], [], [0, 137438953808, 68719476737, 206158438481, 206158442832, 206158446673, 137438954753], [0, 68719476752, 68719476737, 206158435586, 206158431507, 206158435588, 68719476741, 206158455120], [], [], [0, 137438953792, 68719476737, 206158438465, 206158442816, 137438954497, 206158450753], [0, 68719476752, 68719476737, 206158435330, 206158431251, 68719476740, 206158435333, 206158455104], [], [0, 68719476752, 68719476737, 206158435330, 206158431251, 206158435588, 206158435333], [0, 137438954256, 68719476737, 274878108674, 206158431251, 274878108932, 274878108677, 206158455104], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158446625, 206158450721], [], [0, 137438953760, 68719476737, 206158438481, 206158446625, 206158450721], [0, 68719476752, 68719476737, 206158435586, 206158434820, 206158434821, 206158430742], [], [], [0, 137438953760, 68719476737, 206158438465, 206158446625, 206158450721], [0, 68719476752, 68719476737, 206158435330, 206158434820, 206158434821, 206158430742], [], [], [], [0, 206158438720, 206158438465, 206158435330, 274878174466, 274878239746], [0, 206158435360, 206158435360, 274878054736, 274878177616, 274878239776], [0, 206158443024, 206158443009, 206158435330, 274878112064, 206158446880, 206158450976], [], [0, 137438954000, 68719476737, 274878305282, 274878304772, 274878304773, 206158430742], [0, 206158443024, 206158443009, 274878305282, 274878112064, 206158446880, 206158450976, 206158455072], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442784, 206158446625, 206158450721], [0, 68719476752, 68719476737, 68719476738, 206158430739, 206158434820, 206158434821, 206158455072], [], [0, 68719476752, 68719476737, 206158435586, 206158430739, 206158434820, 206158434821], [0, 137438954256, 68719476737, 274878108930, 206158430739, 274878108164, 274878108165, 206158455072], [], [], [0, 68719476752, 68719476737, 206158435330, 206158430739, 206158434820, 206158434821], [0, 137438954256, 68719476737, 274878108674, 206158430739, 274878108164, 274878108165, 206158455072], [], [], [0, 206158442784, 68719476737, 206158442754, 206158430739, 274878169619, 274878235155], [0, 274878112064, 206158435104, 274878050624, 274878112064, 274878173984, 274878239520], [0, 137438954256, 68719476737, 274878108674, 206158430739, 274878108164, 274878108165, 206158430742], [], [], [], [0, 68719476752, 137438953985, 137438953985, 137438954497, 137438954753, 137438955009], [], [0, 137438953792, 137438953985, 206158438465, 137438954497, 206158450753, 206158454849], [], [0, 137438953792, 137438953985, 206158438465, 206158446673, 206158450753, 206158454849], [], [0, 68719476752, 206158438465, 206158435330, 274878174466, 274878239746, 274878305282], [0, 68719476752, 206158443009, 206158435330, 274878111809, 343601664035, 343602708515, 343603757091]]

private def exteriorPlan28_21_22 : List (List Nat) :=
  [[], [], [0, 68719476752, 137438953985, 137438953985, 68719476785, 137438954497, 137438954753, 137438955009], [0, 68719476752, 137438953985, 206158435586, 274878039315, 206158435588, 137438953733, 206158435590], [], [0, 68719476752, 137438953985, 206158435330, 274878039059, 137438953732, 206158435333, 206158435334], [0, 137438954256, 137438953985, 274878108674, 274878039059, 274878108932, 274878108677, 274878108678], [], [], [], [0, 137438953760, 137438954497, 137438953985, 206158446625, 206158450721, 206158454817], [], [0, 137438953760, 137438954497, 206158438481, 206158446625, 206158450721, 206158454817], [], [0, 68719476752, 137438953985, 206158435586, 206158434820, 206158434821, 206158434822], [0, 206158443024, 206158443009, 206158435586, 274878111825, 206158446625, 206158450721, 206158454817], [], [], [0, 137438953760, 137438954753, 206158438465, 206158446625, 206158450721, 206158454817], [], [0, 68719476752, 137438953985, 206158435330, 206158434820, 206158434821, 206158434822], [0, 206158443024, 206158443009, 206158435330, 274878111809, 206158446625, 206158450721, 206158454817], [], [], [0, 68719476752, 137438953985, 206158435330, 206158434820, 206158434821, 206158434822], [0, 206158443024, 206158443009, 206158435330, 274878111809, 206158446625, 206158450721, 206158454817], [], [], [0, 206158438720, 206158438465, 274878174466, 274878174466, 274878239746, 274878305282], [0, 274878054736, 274878054481, 274877993026, 274878043396, 274878054661, 343603761218], [0, 206158443024, 206158443009, 137438953730, 274877988899, 343601664035, 343602708515, 343603757091], [], [], [0, 68719476752, 137438954497, 137438953730, 274878169619, 206158434820, 206158434821, 206158434822], [0, 137438954256, 137438954497, 274878108930, 274878169619, 274878108164, 274878108165, 274878108166], [], [0, 137438954256, 137438954753, 274878108674, 274878235155, 274878108164, 274878108165, 274878108166], [], [0, 137438954256, 137438955009, 274878108674, 274878300691, 274878108164, 274878108165, 274878108166], [], [0, 206158442784, 137438953985, 206158442754, 274878039059, 274878169619, 274878235155, 274878300691], [0, 274878112064, 274878111809, 274878108674, 343602708515, 274878112004, 274878112005, 343603757091], [], [], [], [], [], [], [], [0, 68719476752], [0, 68719476752, 68719476752, 137438953985, 137438954241, 137438954768], [], [0, 68719476752, 68719476752, 137438953985, 137438954241, 137438954512], [], [0, 68719476752, 68719476752, 68719476768, 68719476784, 137438954512, 137438954768], [0, 68719476752, 68719476752, 68719476768, 68719476784, 137438954512, 137438954768, 137438955024], [], [], [0, 137438953776], [0, 68719476752, 137438953776, 68719476768, 137438954256, 206158450992], [0, 137438954512, 137438953776, 274878173954, 137438954256, 206158446896], [], [], []]

private def exteriorPlan28_21_23 : List (List Nat) :=
  [[0, 137438953760], [0, 68719476752, 137438953760, 137438954000, 68719476784, 206158450976], [0, 137438954512, 137438953760, 137438954000, 274878173699, 206158446880], [], [], [0, 68719476752, 137438953760, 206158438704, 206158442784], [0, 137438954768, 137438953760, 206158438704, 206158442784, 206158450976], [0, 137438954512, 137438953760, 206158438704, 206158442784, 206158446880], [], [], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954241, 68719476817, 137438955009], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 68719476801, 137438955009], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 68719476801, 68719476817, 137438955009], [0, 68719476752, 68719476737, 206158435842, 206158435843, 206158431764, 206158431765], [], [], [0, 137438953776, 68719476737, 206158438449, 137438954241, 206158454833], [], [0, 137438953776, 68719476737, 206158438449, 137438954241, 206158450992, 206158454833], [0, 68719476752, 68719476737, 206158435074, 206158435843, 206158430997, 206158435078], [], [], [0, 137438953776, 68719476737, 206158438449, 137438954241, 206158446896, 206158454833], [0, 68719476752, 68719476737, 206158435074, 206158435843, 206158430996, 206158435078], [0, 137438954512, 68719476737, 274878173954, 68719476739, 206158430996, 206158430997, 274878173958], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442529, 206158454817], [], [0, 137438953760, 68719476737, 137438953985, 206158442529, 206158450976, 206158454817], [0, 68719476752, 68719476737, 206158435842, 206158434819, 206158430741, 206158434822], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442529, 206158446880, 206158454817], [0, 68719476752, 68719476737, 206158435842, 206158434819, 206158430740, 206158434822], [0, 137438954512, 68719476737, 68719476738, 274878173699, 206158430740, 206158430741, 274878173702], [], [], [], [0, 137438953760, 68719476737, 206158438449, 206158442529, 206158454817], [], [], [0, 206158438704, 206158438449, 206158435074, 274878109186, 274878305026], [0, 206158447120, 206158447105, 206158438704, 206158442784, 274878177584, 206158455072], [0, 206158435104, 206158431009, 274878050656, 274878112096, 274878305056], [], [0, 68719476752, 68719476737, 206158435074, 206158434819, 206158430741, 206158434822], [], [0, 137438954000, 68719476737, 274878239490, 274878239235, 206158430741, 274878108166], [0, 274878239520, 206158435104, 274878050656, 274878112096, 274878239520, 274878305056], [], [], [0, 68719476752, 68719476737, 206158435074, 206158434819, 206158430740, 206158434822], [], [0, 137438954000, 68719476737, 274878173954, 274878173699, 206158430740, 274878108166], [0, 274878173984, 206158435104, 274878050656, 274878112096, 274878173984, 274878305056], [0, 137438954512, 68719476737, 274878173954, 274878173699, 206158430740, 206158430741, 274878173702], []]

private def exteriorPlan28_21_24 : List (List Nat) :=
  [[], [], [], [], [0, 68719476737], [0, 137438953808, 68719476737, 206158438481, 206158442577, 137438954753], [], [0, 68719476752, 68719476737, 137438953985, 137438954241, 68719476801, 137438954753], [], [0, 137438953808, 68719476737, 206158438481, 206158442577, 206158446928, 137438954753], [0, 68719476752, 68719476737, 206158435586, 206158435587, 206158431508, 68719476741, 206158455120], [], [], [0, 137438953776, 68719476737, 206158438449, 137438954241, 206158450737], [], [0, 137438953776, 68719476737, 206158438449, 206158442577, 206158450737], [0, 68719476752, 68719476737, 206158435074, 206158435587, 206158435077, 206158430998], [], [], [0, 137438953776, 68719476737, 206158438449, 137438954241, 206158446896, 206158450737], [0, 68719476752, 68719476737, 206158435074, 68719476739, 206158430996, 206158435077, 206158455088], [], [0, 68719476752, 68719476737, 206158435074, 206158435587, 206158430996, 206158435077], [0, 137438954512, 68719476737, 274878173954, 274878174467, 206158430996, 274878173957, 206158455088], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442529, 206158450721], [], [0, 137438953760, 68719476737, 206158438481, 206158442529, 206158450721], [0, 68719476752, 68719476737, 206158435586, 206158434819, 206158434821, 206158430742], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442529, 206158446880, 206158450721], [0, 68719476752, 68719476737, 68719476738, 206158434819, 206158430740, 206158434821, 206158455072], [], [0, 68719476752, 68719476737, 206158435586, 206158434819, 206158430740, 206158434821], [0, 137438954512, 68719476737, 274878174466, 274878173699, 206158430740, 274878173701, 206158455072], [], [], [], [0, 137438953760, 68719476737, 206158438449, 206158442529, 206158450721], [0, 68719476752, 68719476737, 206158435074, 206158434819, 206158434821, 206158430742], [], [], [], [0, 206158438704, 206158438449, 206158435074, 274878108930, 274878239490], [0, 206158447120, 206158447105, 206158438704, 206158442784, 274878177584, 206158450976], [0, 206158435104, 206158431009, 274878050640, 274878112080, 274878239520], [], [0, 137438954000, 68719476737, 274878305026, 274878304771, 274878108165, 206158430742], [0, 274878305056, 206158435104, 274878050640, 274878112080, 274878239520, 274878305056], [], [], [0, 68719476752, 68719476737, 206158435074, 206158434819, 206158430740, 206158434821], [0, 137438954512, 68719476737, 274878173954, 274878173699, 206158430740, 274878173701, 206158455072], [], [], [0, 137438954000, 68719476737, 274878173954, 274878173699, 206158430740, 274878108165], [0, 274878173984, 206158435104, 274878050640, 274878112080, 274878173984, 274878239520], [0, 137438954512, 68719476737, 274878173954, 274878173699, 206158430740, 274878173701, 206158430742], [], [], []]

private def exteriorPlan28_21_25 : List (List Nat) :=
  [[0, 68719476752, 137438953985, 137438953985, 137438954241, 137438954753, 137438955009], [], [0, 68719476752, 137438953985, 137438953985, 137438954241, 68719476801, 137438954753, 137438955009], [0, 68719476752, 137438953985, 206158435586, 206158435587, 274878039316, 137438953733, 206158435590], [], [], [0, 137438953776, 137438953985, 206158438449, 137438954241, 206158450737, 206158454833], [], [0, 137438953776, 137438953985, 206158438449, 206158442577, 206158450737, 206158454833], [], [0, 68719476752, 206158438449, 206158435074, 274878108930, 274878239490, 274878305026], [0, 206158435104, 274878050385, 274878050385, 274878111825, 274878235185, 274878300721], [], [0, 68719476752, 137438953985, 206158435074, 137438953731, 274878038804, 206158435077, 206158435078], [0, 137438954512, 137438953985, 274878173954, 274878174467, 274878038804, 274878173957, 274878173958], [], [], [], [0, 137438953760, 137438954241, 137438953985, 206158442529, 206158450721, 206158454817], [], [0, 137438953760, 137438954241, 206158438481, 206158442529, 206158450721, 206158454817], [], [0, 68719476752, 206158442529, 206158435586, 206158434819, 274878239235, 274878304771], [0, 206158434864, 274878111825, 274878050385, 274878111825, 274878235425, 274878300961], [], [0, 68719476752, 137438954241, 137438953730, 206158434819, 274878104084, 206158434821, 206158434822], [0, 137438954512, 137438954241, 274878174466, 274878173699, 274878104084, 274878173701, 274878173702], [], [], [], [0, 137438953760, 137438954753, 206158438449, 206158442529, 206158450721, 206158454817], [], [0, 68719476752, 137438953985, 206158435074, 206158434819, 206158434821, 206158434822], [0, 206158435104, 274878235425, 274878050401, 274878111841, 274878235425, 274878300961], [], [], [0, 68719476752, 137438953985, 206158435074, 206158434819, 206158434821, 206158434822], [0, 206158435104, 274878300961, 274878050385, 274878111825, 274878235425, 274878300961], [], [], [0, 206158438704, 206158438449, 274878108930, 274878108930, 274878239490, 274878305026], [0, 206158447120, 206158447105, 274878108930, 343601714435, 274878107684, 343602704420, 343603752996], [], [0, 274878050640, 274878050385, 274877993010, 274878043395, 274878050565, 343603761202], [0, 343601721680, 343601721425, 274877993010, 343601714435, 343601721680], [], [0, 137438954512, 137438954753, 274878173954, 274878173699, 274878235156, 274878173701, 274878173702], [], [0, 137438954512, 137438955009, 274878173954, 274878173699, 274878300692, 274878173701, 274878173702], [], [0, 137438954000, 137438953985, 274878173954, 274878173699, 274878104084, 274878108165, 274878108166], [0, 274878173984, 206158443009, 274878173954, 274878173699, 274877919764, 274878173701, 274878173702], [], [], [], [], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954497, 68719476817], [], [0, 137438953792, 68719476737, 206158438465, 206158442561, 137438954497], [], [0, 137438953792, 68719476737, 206158438465, 206158442561, 137438954497, 206158451008]]

private def exteriorPlan28_21_26 : List (List Nat) :=
  [[0, 68719476752, 68719476737, 206158435330, 206158435331, 68719476740, 206158431253, 206158455104], [], [], [0, 137438953776, 68719476737, 206158438449, 137438954241, 206158446641], [], [0, 137438953776, 68719476737, 206158438449, 137438954241, 206158446641, 206158450992], [0, 68719476752, 68719476737, 206158435074, 68719476739, 206158435076, 206158430997, 206158455088], [], [], [0, 137438953776, 68719476737, 206158438449, 206158442561, 206158446641], [0, 68719476752, 68719476737, 206158435074, 206158435331, 206158435076, 206158430998], [], [0, 68719476752, 68719476737, 206158435074, 206158435331, 206158435076, 206158430997], [0, 137438954768, 68719476737, 274878239490, 274878239747, 274878239492, 206158430997, 206158455088], [], [], [], [0, 137438953760, 68719476737, 137438953985, 206158442529, 206158446625], [], [0, 137438953760, 68719476737, 137438953985, 206158442529, 206158446625, 206158450976], [0, 68719476752, 68719476737, 68719476738, 206158434819, 206158434820, 206158430741, 206158455072], [], [], [0, 137438953760, 68719476737, 206158438465, 206158442529, 206158446625], [0, 68719476752, 68719476737, 206158435330, 206158434819, 206158434820, 206158430742], [], [0, 68719476752, 68719476737, 206158435330, 206158434819, 206158434820, 206158430741], [0, 137438954768, 68719476737, 274878239746, 274878239235, 274878239236, 206158430741, 206158455072], [], [], [], [0, 137438953760, 68719476737, 206158438449, 206158442529, 206158446625], [0, 68719476752, 68719476737, 206158435074, 206158434819, 206158434820, 206158430742], [], [0, 68719476752, 68719476737, 206158435074, 206158434819, 206158434820, 206158430741], [0, 137438954768, 68719476737, 274878239490, 274878239235, 274878239236, 206158430741, 206158455072], [], [], [], [], [0, 206158438704, 206158438449, 206158435074, 274878108674, 274878173954], [0, 206158435360, 206158435360, 274878054704, 274878108704, 274878177584], [0, 206158435104, 206158431009, 274878050624, 274878112064, 274878173984], [], [0, 137438954000, 68719476737, 274878305026, 274878304771, 274878108164, 206158430742], [0, 274878305056, 206158435104, 274878050624, 274878112064, 274878173984, 274878305056], [], [], [0, 137438954000, 68719476737, 274878239490, 274878239235, 274878108164, 206158430741], [0, 274878239520, 206158435104, 274878050624, 274878112064, 274878173984, 274878239520], [0, 137438954768, 68719476737, 274878239490, 274878239235, 274878239236, 206158430741, 206158430742], [], [], [], [0, 68719476752, 137438953985, 137438953985, 137438954241, 137438954497, 137438955009], [], [0, 137438953792, 137438953985, 206158438465, 206158442561, 137438954497, 206158454849], [0, 68719476752, 137438953985, 206158435330, 206158435331, 137438953732, 274878039061, 206158435334], [], [], [0, 137438953776, 137438953985, 206158438449, 137438954241, 206158446641, 206158454833], [0, 68719476752, 137438953985, 206158435074, 137438953731, 206158435076, 274878038805, 206158435078], [], []]

private def exteriorPlan28_21_27 : List (List Nat) :=
  [[0, 137438953776, 137438953985, 206158438449, 206158442561, 206158446641, 206158454833], [], [0, 68719476752, 206158438449, 206158435074, 274878108674, 274878173954, 274878305026], [0, 206158435104, 274878050369, 274878050369, 274878111809, 274878169649, 274878300721], [0, 137438954768, 137438953985, 274878239490, 274878239747, 274878239492, 274878038805, 274878239494], [], [], [], [0, 137438953760, 137438954241, 137438953985, 206158442529, 206158446625, 206158454817], [0, 68719476752, 137438954241, 137438953730, 206158434819, 206158434820, 274878104085, 206158434822], [], [], [0, 137438953760, 137438954241, 206158438465, 206158442529, 206158446625, 206158454817], [], [0, 68719476752, 206158442529, 206158435330, 206158434819, 274878173699, 274878304771], [0, 206158434864, 274878111809, 274878050369, 274878111809, 274878169889, 274878300961], [0, 137438954768, 137438954241, 274878239746, 274878239235, 274878239236, 274878104085, 274878239238], [], [], [], [0, 137438953760, 137438954497, 206158438449, 206158442529, 206158446625, 206158454817], [], [0, 68719476752, 137438953985, 206158435074, 206158434819, 206158434820, 206158434822], [0, 206158435104, 274878169889, 274878050401, 274878111841, 274878169889, 274878300961], [0, 137438954768, 137438954497, 274878239490, 274878239235, 274878239236, 274878169621, 274878239238], [], [], [], [0, 68719476752, 137438953985, 206158435074, 206158434819, 206158434820, 206158434822], [0, 206158435104, 274878300961, 274878050369, 274878111809, 274878169889, 274878300961], [], [], [0, 206158438704, 206158438449, 274878173954, 274878108674, 274878173954, 274878305026], [0, 274878108704, 274878104609, 274878108674, 274878054659, 274878108164, 343603753026], [], [0, 274878173984, 274878169889, 274878173954, 274878173699, 274878050564, 343603757106], [0, 274877989424, 274877923889, 274877988914, 274877989379, 274877985284, 343601721606], [], [0, 137438954768, 137438955009, 274878239490, 274878239235, 274878239236, 274878300693, 274878239238], [], [0, 137438954000, 137438953985, 274878239490, 274878239235, 274878108164, 274878104085, 274878108166], [0, 274878239520, 206158443009, 274878239490, 274878239235, 274878239236, 274877919765, 274878239238], [], [], [], [], [0, 68719476752, 137438953985, 137438953985, 137438954241, 137438954497, 137438954753], [], [0, 137438953792, 137438953985, 206158438465, 206158442561, 137438954497, 206158450753], [], [0, 137438953792, 137438953985, 206158438465, 206158442561, 206158446673, 206158450753], [0, 68719476752, 137438953985, 206158435330, 206158435331, 206158435588, 206158435333, 274878039062], [], [], [0, 137438953776, 137438953985, 206158438449, 137438954241, 206158446641, 206158450737], [], [0, 137438953776, 137438953985, 206158438449, 206158442577, 206158446641, 206158450737], [0, 68719476752, 137438953985, 206158435074, 206158435587, 206158435076, 206158435077, 274878038806], [], [], [0, 137438953776, 137438953985, 206158438449, 206158442561, 206158446641, 206158450737], [0, 68719476752, 137438953985, 206158435074, 206158435331, 206158435076, 206158435077, 274878038806], [], []]

private def exteriorPlan28_21_28 : List (List Nat) :=
  [[0, 68719476752, 206158438449, 206158435074, 274878108674, 274878173954, 274878239490], [0, 206158435104, 274878050369, 274878050369, 274878111809, 274878169649, 274878235185], [0, 137438955024, 137438953985, 274878305026, 274878305283, 274878305028, 274878305029, 274878038806], [], [], [], [0, 137438953760, 137438954241, 137438953985, 206158442529, 206158446625, 206158450721], [], [0, 137438953760, 137438954241, 206158438481, 206158442529, 206158446625, 206158450721], [0, 68719476752, 137438954241, 206158435586, 206158434819, 206158434820, 206158434821, 274878104086], [], [], [0, 137438953760, 137438954241, 206158438465, 206158442529, 206158446625, 206158450721], [0, 68719476752, 137438954241, 206158435330, 206158434819, 206158434820, 206158434821, 274878104086], [], [], [0, 68719476752, 206158442529, 206158435330, 206158434819, 274878173699, 274878239235], [0, 206158434864, 274878111809, 274878050369, 274878111809, 274878169889, 274878235425], [0, 137438955024, 137438954241, 274878305282, 274878304771, 274878304772, 274878304773, 274878104086], [], [], [], [0, 137438953760, 137438954497, 206158438449, 206158442529, 206158446625, 206158450721], [0, 68719476752, 137438954497, 206158435074, 206158434819, 206158434820, 206158434821, 274878169622], [], [], [0, 68719476752, 137438953985, 206158435074, 206158434819, 206158434820, 206158434821], [0, 206158435104, 274878169889, 274878050385, 274878111825, 274878169889, 274878235425], [0, 137438955024, 137438954497, 274878305026, 274878304771, 274878304772, 274878304773, 274878169622], [], [], [], [0, 68719476752, 137438953985, 206158435074, 206158434819, 206158434820, 206158434821], [0, 206158435104, 274878235425, 274878050369, 274878111809, 274878169889, 274878235425], [0, 137438955024, 137438954753, 274878305026, 274878304771, 274878304772, 274878304773, 274878235158], [], [], [], [0, 206158438704, 206158438449, 274878173954, 274878108674, 274878173954, 274878239490], [0, 274878108704, 274878104609, 274878108674, 274878054659, 274878108164, 343602704450], [], [0, 274878173984, 274878169889, 274878173954, 274878173699, 274878050564, 343602708530], [0, 274877989424, 274877923889, 274877988914, 274877989379, 274877985284, 343601721605], [], [0, 137438954000, 137438953985, 274878305026, 274878304771, 274878108164, 274878108165, 274878104086], [0, 274878305056, 206158443009, 274878305026, 274878304771, 274878304772, 274878304773, 274877919766], [], [], [], [0, 68719476752, 137438953985, 137438953985, 137438954241, 137438954497, 137438954753, 137438955009], [], [0, 137438953792, 137438953985, 206158438465, 206158442561, 137438954497, 206158450753, 206158454849], [0, 68719476752, 137438953985, 206158435330, 206158435331, 206158435588, 206158435333, 206158435334], [], [], [0, 137438953776, 137438953985, 206158438449, 137438954241, 206158446641, 206158450737, 206158454833], [0, 68719476752, 137438953985, 206158435074, 206158435587, 206158435076, 206158435077, 206158435078], [], [0, 68719476752, 137438953985, 206158435074, 206158435331, 206158435076, 206158435077, 206158435078], [], [0, 68719476752, 137438953985, 206158435074, 206158435331, 206158435076, 206158435077, 206158435078], [], [0, 137438954256, 206158438449, 274878108674, 274878108674, 274878173954, 274878239490, 274878305026], [0, 274878050624, 274878050369, 274877988914, 274878039059, 274878050564, 274878050565, 343603757106]]

private def exteriorPlan28_21_29 : List (List Nat) :=
  [[], [], [], [0, 137438953760, 137438954241, 137438953985, 206158442529, 206158446625, 206158450721, 206158454817], [0, 68719476752, 137438954241, 206158435586, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 68719476752, 137438954241, 206158435330, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 68719476752, 137438954241, 206158435330, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 137438954000, 206158442529, 206158442514, 274878043139, 274878173699, 274878239235, 274878304771], [0, 274878112064, 274878111809, 274878104594, 274877988899, 274878112004, 274878112005, 343603757091], [], [], [0, 68719476752, 137438954497, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 68719476752, 137438954497, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 137438954000, 137438953985, 274878108930, 274878043395, 274878108164, 274878108165, 274878108166], [0, 206158443024, 274878169889, 274878169874, 274878169619, 274877985284, 274877985285, 274877985286], [], [], [0, 68719476752, 137438954753, 206158435074, 206158434819, 206158434820, 206158434821, 206158434822], [], [0, 137438954000, 137438953985, 274878108674, 274878043139, 274878108164, 274878108165, 274878108166], [0, 206158443024, 274878235425, 274878235410, 274878235155, 274877985284, 274877985285, 274877985286], [], [], [0, 137438954000, 137438953985, 274878108674, 274878043139, 274878108164, 274878108165, 274878108166], [0, 206158443024, 274878300961, 274878300946, 274878300691, 274877985284, 274877985285, 274877985286], [], [], [0, 206158438704, 206158438449, 274878173954, 274878108674, 274878173954, 274878239490, 274878305026], [0, 274878108704, 274878104609, 274878108674, 274878054659, 274878108164, 274878054661, 343603753026], [], [0, 274878173984, 274878169889, 274878173954, 274878173699, 274878050564, 274878050565, 343603757106], [0, 343602709040, 343602643505, 343602708530, 343602708995, 343602704900, 343601721605, 343601721606]]

private def exteriorPlan28_21 : List (List Nat) := [exteriorPlan28_21_0, exteriorPlan28_21_1, exteriorPlan28_21_2, exteriorPlan28_21_3, exteriorPlan28_21_4, exteriorPlan28_21_5, exteriorPlan28_21_6, exteriorPlan28_21_7, exteriorPlan28_21_8, exteriorPlan28_21_9, exteriorPlan28_21_10, exteriorPlan28_21_11, exteriorPlan28_21_12, exteriorPlan28_21_13, exteriorPlan28_21_14, exteriorPlan28_21_15, exteriorPlan28_21_16, exteriorPlan28_21_17, exteriorPlan28_21_18, exteriorPlan28_21_19, exteriorPlan28_21_20, exteriorPlan28_21_21, exteriorPlan28_21_22, exteriorPlan28_21_23, exteriorPlan28_21_24, exteriorPlan28_21_25, exteriorPlan28_21_26, exteriorPlan28_21_27, exteriorPlan28_21_28, exteriorPlan28_21_29].flatten

private def exteriorPlan28_22_0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [0, 68719476820], [0, 68719476819], [0, 68719476803], [0, 68719476818], [0, 68719476802], [], [0, 68719476786], [], [0, 68719476786], [], [0, 68719476771], [0, 206158451267], [0, 68719476817], [], [0, 68719476801], [], [], [0, 68719476801], [0, 137438954049], [0, 68719476801, 68719476786, 68719476786, 68719476801, 68719476817], [], [], [0, 68719476785], [], [0, 68719476785], [0, 137438954033], [], [], [0, 68719476785], [0, 137438954033], [], [], [], [], [0, 68719476755], [0, 206158451011], [0, 137438954065], [0, 137438954049], [0, 137438954033, 137438954033, 68719476785, 206158446898, 206158450994], [], [], [], [0, 68719476769], [], [0, 68719476769], [0, 137438954273], [], []]

private def exteriorPlan28_22_1 : List (List Nat) :=
  [[0, 68719476769], [0, 137438954273], [], [], [0, 68719476754], [], [0, 137438954049], [], [0, 206158447185], [0, 274878120529], [0, 137438954273, 68719476754, 137438954273, 206158446883, 206158450979], [], [], [], [0, 68719476769], [0, 137438954273], [], [], [0, 68719476754], [0, 68719476769, 68719476754, 137438954258, 137438954529, 137438954770], [], [], [0, 137438954033], [], [0, 206158443089], [0, 274878181969], [0, 206158447153], [], [], [], [0, 68719476754], [0, 206158442818], [], [0, 206158446898], [], [], [0, 206158447153], [0, 206158439473], [0, 206158451249], [], [], [0, 137438954258], [0, 206158442818], [], [0, 206158446898], [0, 137438954273, 137438954258, 274878239779, 274878239524, 274878239779], [0, 68719476816], [], [0, 68719476800], [], [], [], [], [], [], [0, 68719476800], [0, 137438954048], [0, 68719476800, 68719476786, 68719476786, 68719476800, 68719476816], [0, 137438953808], [0, 137438953792], [], [], [0, 68719476785], [0, 137438953808]]

private def exteriorPlan28_22_2 : List (List Nat) :=
  [[0, 137438953792], [], [], [], [0, 68719476769], [0, 137438953808], [0, 137438953792], [0, 68719476800, 68719476769, 137438954258, 137438954003, 68719476800, 68719476816], [], [], [0, 68719476784], [], [], [], [], [], [0, 68719476784], [0, 137438954032], [0, 137438953808], [], [0, 68719476801], [0, 137438953808], [0, 137438953776], [], [], [], [0, 68719476769], [0, 137438953808], [0, 68719476784, 68719476769, 68719476754, 68719476784, 68719476801, 68719476816], [0, 137438953776], [], [], [], [], [], [], [0, 68719476784], [0, 137438954032], [0, 68719476817], [0, 137438953792], [0, 137438953776], [], [], [], [0, 68719476769], [0, 68719476784, 68719476769, 68719476769, 68719476784, 68719476800, 68719476817], [0, 137438953792], [0, 137438953776], [], [], [], [], [], [], [], [], [0, 68719476739], [0, 206158450755], [0, 137438954064], [0, 137438954048], [0, 137438954032, 137438954032, 68719476784, 206158446642, 206158450738], [0, 137438953808], [0, 137438953792], []]

private def exteriorPlan28_22_3 : List (List Nat) :=
  [[0, 137438953776], [], [0, 137438953776], [], [0, 137438953776, 137438953776, 206158442816, 206158446896, 206158450992], [0, 274878050624], [], [], [0, 68719476784, 68719476769, 68719476769, 68719476739, 68719476740, 68719476741], [0, 137438953792, 137438953792, 206158438720, 206158442561, 68719476800, 206158450753], [0, 137438953776, 137438953776, 206158438704, 68719476739, 274878169874, 274878235410], [], [], [], [0, 68719476768], [], [], [], [], [], [0, 68719476768], [0, 137438954272], [0, 137438953808], [], [0, 68719476801], [0, 137438953808], [], [], [0, 68719476785], [0, 137438953808], [0, 68719476768, 68719476785, 68719476768, 68719476755, 68719476801, 68719476816], [0, 137438953760], [], [], [], [], [], [], [0, 68719476768], [0, 137438954272], [0, 68719476817], [0, 137438953792], [], [], [0, 68719476785], [0, 68719476768, 68719476785, 68719476768, 68719476785, 68719476800, 68719476817], [0, 137438953792], [0, 137438953760], [], [], [], [], [], [], [0, 68719476738], [], [0, 137438954048], [], [0, 206158447184], [0, 274878120528], [0, 137438954272, 68719476738, 137438954272, 206158446627, 206158450723], [0, 137438953808], [0, 137438953792], []]

private def exteriorPlan28_22_4 : List (List Nat) :=
  [[0, 68719476768, 68719476785, 68719476738, 68719476785, 68719476740, 68719476741], [0, 137438953792, 137438953792, 206158438465, 206158442816, 68719476800, 206158450753], [], [], [0, 137438953760], [], [0, 137438953760], [], [0, 137438953760, 137438953760, 206158438720, 206158446880, 206158450976], [0, 274878112064], [0, 137438953760, 137438953760, 68719476738, 206158442784, 274878169619, 274878235155], [], [], [], [], [], [], [], [0, 68719476768], [0, 137438954272], [0, 68719476817], [], [0, 68719476801], [0, 68719476768, 68719476801, 68719476768, 68719476784, 68719476801, 68719476817], [0, 137438953776], [0, 137438953760], [], [], [], [], [], [], [0, 68719476738], [0, 68719476768, 68719476738, 137438954242, 137438954528, 137438954754], [], [], [0, 137438954032], [], [0, 206158443088], [0, 274878181968], [0, 206158447152], [0, 137438953808], [0, 68719476768, 68719476801, 68719476738, 68719476739, 68719476801, 68719476741], [], [0, 137438953776], [0, 137438953776, 137438953776, 206158438449, 68719476784, 206158446896, 206158450737], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 68719476768, 206158442529, 206158446880, 206158450721], [], [], [0, 137438953760], [], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158450976], [0, 206158435104], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880, 68719476816], [], [], [], [], [], [], []]

private def exteriorPlan28_22_5 : List (List Nat) :=
  [[0, 68719476738], [0, 206158442562], [], [0, 206158446642], [], [], [0, 206158447152], [0, 206158439472], [0, 206158451248], [0, 68719476817], [0, 137438953792], [], [0, 137438953776], [], [0, 137438953776], [0, 137438953776, 137438953776, 68719476768, 206158442816, 206158446896, 206158450992], [], [], [0, 137438953760], [], [0, 137438953760], [0, 137438953760, 137438953760, 206158438720, 68719476784, 206158446880, 206158450976], [], [], [0, 137438953760], [0, 137438953760, 137438953760, 206158438704, 206158442784, 68719476800, 206158450976], [], [], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880], [0, 206158435104], [0, 137438953760, 137438953760, 206158438704, 206158442784, 206158446880, 206158450976], [], [], [], [], [], [], [0, 137438954242], [0, 206158442562], [], [0, 206158446642], [0, 137438954272, 137438954242, 274878235683, 274878235428, 274878235683], [0, 137438953553], [0, 137438953537], [0, 137438953776, 137438953521, 206158438449, 68719476785, 206158446641, 206158450737], [], [0, 137438953760, 137438953505, 68719476769, 206158442529, 206158446625, 206158450721], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158446625, 206158450721], [], [0, 137438953760, 137438953505, 206158438449, 206158442529, 206158446625, 206158450721], [], [0, 137438953760, 137438953505, 274878108674, 274878108674, 274878173954, 274878239490], [0, 137438953760, 137438953505, 274877988914, 274877988899, 274878173984, 274878239520], [], [], [], [], [0, 68719476752], [], [], [0, 68719476752], [0, 137438954256], [0, 137438954000]]

private def exteriorPlan28_22_6 : List (List Nat) :=
  [[], [], [], [0, 68719476752], [0, 137438954256], [0, 137438954000], [], [], [], [0, 68719476737], [], [0, 137438953792], [], [], [], [], [0, 206158446928], [0, 274878120272], [0, 206158439696], [0, 274878054736], [0, 68719476752, 137438953792, 68719476786, 68719476786, 206158446928, 206158451008], [], [], [0, 68719476737], [], [0, 206158442832], [0, 206158439184], [], [], [0, 206158442816], [0, 206158439184], [], [0, 206158442816], [0, 206158439184], [], [], [], [0, 68719476737], [], [0, 206158438736], [0, 206158443024], [], [], [0, 206158438720], [0, 206158443024], [], [0, 206158438720], [0, 206158443024], [], [0, 137438954000, 68719476737, 137438954000, 137438954256, 68719476740, 68719476741], [0, 137438954000, 137438953792, 206158438720, 206158442816, 137438954512, 68719476816], [], [], [], [], [0, 68719476752], [0, 137438953776], [0, 137438954000], [], [], [], [0, 68719476737], [], [0, 68719476737]]

private def exteriorPlan28_22_7 : List (List Nat) :=
  [[], [0, 206158442577], [0, 68719476752, 137438953808, 137438954032, 68719476784, 206158446928, 137438954768], [], [], [0, 137438953776], [], [], [], [], [0, 206158442832], [0, 274878181712], [0, 206158439696], [0, 68719476802], [0, 206158439184], [], [], [0, 68719476752, 137438953776, 137438954256, 206158446896, 206158450737], [0, 206158439184], [], [0, 137438954256, 137438953776, 206158442832, 206158446896, 206158450992], [0, 206158439184], [], [], [], [0, 68719476737], [], [0, 206158438736], [0, 206158434864], [0, 137438954000, 68719476737, 137438954000, 68719476739, 137438954512, 68719476741], [], [], [], [0, 206158438704], [0, 206158434864], [], [0, 206158438704], [0, 274878050640], [0, 137438954000, 137438953776, 206158438704, 137438954256, 206158446896, 68719476816], [], [], [], [], [0, 68719476737], [], [0, 137438953792], [], [0, 206158442561], [0, 68719476752, 137438953792, 137438954032, 68719476784, 137438954512, 206158451008], [], [], [0, 137438953776], [], [0, 68719476752, 137438953776, 137438954256, 206158446641, 206158450992], [0, 206158439184], [], [], [], [], [], [0, 206158446896], [0, 206158435376], [0, 68719476818], [0, 274878054704]]

private def exteriorPlan28_22_8 : List (List Nat) :=
  [[0, 206158439184], [], [0, 137438954256, 137438953776, 206158442816, 206158446896, 206158450992], [0, 206158439184], [], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438954000, 137438954241, 137438954497, 137438954768], [], [], [0, 206158438720], [0, 206158434864], [0, 137438954000, 137438953792, 206158438720, 68719476784, 137438954512, 206158451008], [], [], [], [0, 206158438704], [0, 206158434864], [0, 137438954000, 137438953776, 206158438704, 137438954256, 68719476800, 206158450992], [], [], [0, 206158438704], [0, 274878050624], [0, 137438954000, 137438953776, 206158438704, 206158442816, 206158446896, 206158450992], [], [], [], [0, 137438954241], [], [0, 137438953537], [], [0, 206158442561], [0, 206158439169], [], [], [0, 137438953521], [], [0, 68719476752, 137438954241, 206158442577, 206158446641, 206158450737], [0, 206158439169], [], [], [0, 68719476752, 137438954241, 206158442561, 206158446641, 206158450737], [0, 206158439169], [], [], [0, 137438954256, 137438954241, 274878174467, 274878108932, 274878173957], [0, 274878054704], [0, 274877923634], [], [], [0, 68719476752, 137438954241, 68719476754, 137438954241, 137438954497, 137438954753], [0, 137438954000, 137438954241, 274878104594, 274878043139, 206158446610, 274878235666], [0, 137438954000, 137438953521, 137438953490, 206158438659, 274878042884, 274878042885], [], [], [], [], [], [0, 68719476752], [0, 137438954256], [], [0, 137438953760], [0, 137438954256]]

private def exteriorPlan28_22_9 : List (List Nat) :=
  [[], [], [], [0, 68719476737], [], [0, 68719476737], [], [0, 206158438481], [0, 68719476752, 137438953808, 68719476768, 137438954272, 206158446928, 137438954768], [], [], [0, 68719476737], [], [0, 206158442832], [0, 206158435104], [0, 137438954256, 68719476737, 68719476738, 137438954256, 137438954512, 68719476741], [], [], [], [0, 137438953760], [], [], [0, 206158438736], [0, 206158447120], [0, 206158443024], [], [], [0, 68719476752, 137438953760, 137438954000, 206158446880, 206158450721], [0, 206158443024], [], [0, 137438954000, 137438953760, 206158438736, 206158446880, 206158450976], [0, 206158443024], [], [], [], [0, 206158442784], [0, 206158435104], [], [0, 206158442784], [0, 274878112080], [0, 137438954256, 137438953760, 137438954000, 206158442784, 206158446880, 68719476816], [], [], [], [], [0, 68719476737], [], [0, 137438953792], [], [0, 206158438465], [0, 68719476752, 137438953792, 68719476768, 137438954272, 137438954512, 206158451008], [], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954256, 137438954497, 137438954768], [], [], [0, 206158442816], [0, 206158435104], [0, 137438954256, 137438953792, 68719476768, 206158442816, 137438954512, 206158451008], [], [], [], [0, 137438953760]]

private def exteriorPlan28_22_10 : List (List Nat) :=
  [[], [0, 68719476752, 137438953760, 137438954000, 206158446625, 206158450976], [0, 206158443024], [], [], [], [0, 206158438720], [0, 206158435360], [0, 206158443024], [], [0, 137438954000, 137438953760, 206158438720, 206158446880, 206158450976], [0, 206158443024], [], [], [], [0, 206158442784], [0, 206158435104], [0, 137438954256, 137438953760, 137438954000, 206158442784, 68719476800, 206158450976], [], [], [0, 206158442784], [0, 274878112064], [0, 137438954256, 137438953760, 206158438720, 206158442784, 206158446880, 206158450976], [], [], [], [0, 137438953985], [], [0, 137438953537], [], [0, 206158438465], [0, 206158443009], [], [0, 68719476752, 137438953985, 137438953985, 68719476755, 137438954497, 137438954753], [0, 137438954256, 137438953985, 274878108674, 274878039059, 206158446850, 274878235667], [], [], [], [0, 137438953505], [], [0, 68719476752, 137438953985, 206158438481, 206158446625, 206158450721], [0, 206158443009], [], [], [0, 68719476752, 137438953985, 206158438465, 206158446625, 206158450721], [0, 206158443009], [], [], [0, 274878174466], [0, 274878054736, 274878054481, 274877993026, 274878043396, 274878239776], [0, 274877923619], [0, 137438954256, 137438953505, 206158442754, 137438953491, 274878108164, 274878108165], [], [], [], [], [], [0, 68719476737], [], [0, 68719476737], [0, 68719476752, 68719476737, 137438953985, 137438954241, 137438954512, 137438954768], [], [], [0, 137438953776]]

private def exteriorPlan28_22_11 : List (List Nat) :=
  [[], [0, 206158438449], [0, 206158435104], [], [], [0, 206158438449], [0, 206158435104], [0, 137438954512, 137438953776, 68719476768, 137438954256, 206158446896, 206158450992], [], [], [], [0, 137438953760], [], [0, 206158442529], [0, 206158434864], [], [], [0, 206158442529], [0, 206158434864], [0, 137438954512, 137438953760, 137438954000, 68719476784, 206158446880, 206158450976], [], [], [], [], [0, 206158438704], [0, 206158447120], [0, 206158435104], [], [0, 137438954000, 137438953760, 206158438704, 206158442784, 206158450976], [0, 274878239520], [], [], [0, 137438954000, 137438953760, 206158438704, 206158442784, 206158446880], [0, 274878173984], [0, 137438954512, 137438953760, 206158438704, 206158442784, 206158446880, 206158450976], [], [], [], [0, 137438953985], [0, 68719476752, 137438953985, 137438953985, 137438954241, 68719476756, 137438954753], [], [], [0, 137438953521], [], [0, 206158438449], [0, 274878050385], [0, 137438954512, 137438953985, 274878173954, 137438953731, 274878038804, 274878235412], [], [], [], [0, 137438953505], [], [0, 206158442529], [0, 274878111825], [0, 137438954512, 137438954241, 137438953730, 274878173699, 274878104084, 274878235156], [], [], [], [0, 68719476752, 137438953985, 206158438449, 206158442529, 206158450721], [0, 274878235425], [], [], [0, 274878108930], [0, 206158447120, 206158447105, 274878108930, 274878108930, 274878177584, 274878239490]]

private def exteriorPlan28_22_12 : List (List Nat) :=
  [[], [0, 274878050640, 274878050385, 274877993010, 274878043395, 274878239520], [0, 343601721680], [0, 137438954512, 137438953505, 274878173954, 274878173699, 137438953492, 274878235156], [], [], [], [], [0, 137438953985], [], [0, 137438953537], [0, 68719476752, 137438953985, 206158438465, 206158442561, 137438954497, 206158451008], [], [], [0, 137438953521], [0, 68719476752, 137438953985, 206158438449, 137438954241, 206158446641, 206158450992], [], [], [0, 206158438449], [0, 274878050369], [0, 137438954768, 137438953985, 274878239490, 274878108674, 274878173954, 274878239490], [], [], [], [0, 137438953505], [0, 68719476752, 137438954241, 137438953985, 206158442529, 206158446625, 206158450976], [], [], [0, 206158442529], [0, 274878111809], [0, 137438954768, 137438954241, 274878239746, 274878239235, 274878173699, 274878239235], [], [], [], [0, 68719476752, 137438953985, 206158438449, 206158442529, 206158446625], [0, 274878169889], [0, 137438954768, 137438954497, 274878239490, 274878239235, 274878239236, 274878239236], [], [], [], [0, 274878173954], [0, 274878108704, 274878104609, 274878108674, 274878054659, 274878177584], [], [0, 274878173984, 274878169889, 274878173954, 274878173699, 274878173984], [0, 274877989424, 274877923889, 274877988914, 274877989379, 274877985284], [0, 137438954768, 137438953505, 274878239490, 274878239235, 274878239236, 206158450976], [], [], [], [0, 137438953985], [0, 68719476752, 137438953985, 206158438465, 206158442561, 137438954497, 206158450753], [], [0, 68719476752, 137438953985, 206158438449, 137438954241, 206158446641, 206158450737], [0, 137438953776, 137438953985, 137438953730, 274878039059, 274878038804, 137438953733], [], [], [0, 68719476752, 137438954241, 137438953985, 206158442529, 206158446625, 206158450721], [0, 137438953760, 137438954241, 274878104594, 137438953731, 274878104084, 137438953733], [], [0, 137438953760, 137438954497, 274878169874, 274878169619, 137438953732, 137438953733], [], [0, 137438953760, 137438954753, 274878235410, 274878235155, 274878235156, 206158450721], [], [0, 137438954000, 137438953985, 274878108674, 274878043139, 274878173954, 274878239490]]

private def exteriorPlan28_22_13 : List (List Nat) :=
  [[0, 206158443024, 206158443009, 343602708530, 343602708515, 343602704900, 343601656325]]

private def exteriorPlan28_22 : List (List Nat) := [exteriorPlan28_22_0, exteriorPlan28_22_1, exteriorPlan28_22_2, exteriorPlan28_22_3, exteriorPlan28_22_4, exteriorPlan28_22_5, exteriorPlan28_22_6, exteriorPlan28_22_7, exteriorPlan28_22_8, exteriorPlan28_22_9, exteriorPlan28_22_10, exteriorPlan28_22_11, exteriorPlan28_22_12, exteriorPlan28_22_13].flatten

private def exteriorPlan31_22_0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [0, 68719476868], [0, 68719476865], [0, 68719476848], [0, 68719476864], [0, 68719476833], [0, 68719476851], [0, 68719476819], [0, 68719476869], [0, 68719476818], [0, 68719476866], [0, 68719476871], [0, 68719476784], [0, 68719476816], [0, 68719476817], [0, 68719476786], [0, 68719476800], [0, 68719476768], [], [], [], [0, 68719476867], [0, 68719476786], [0, 68719476800], [0, 68719476768], [0, 68719476752], [0, 68719476837], []]

private def exteriorPlan31_22_1 : List (List Nat) :=
  [[], [0, 68719476832], [0, 137438955009], [0, 68719476837], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [], [], [], [], [], [], [0, 68719476870], [0, 137438955139], [0, 68719476752], [0, 68719476837], [], [], [0, 68719476832], [0, 137438955009], [0, 68719476837], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [], [], [], [], [], [], [0, 68719476769], [], [], [0, 137438954000], [0, 137438953985], [], [0, 137438954000], [0, 137438953985], [0, 68719476837], [], [], [0, 68719476832], [0, 137438955009], [0, 68719476837], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [], [], [], [], [], [0, 68719476769], [], [0, 68719476870], [0, 137438955139], [0, 68719476837], [], [], [0, 68719476832]]

private def exteriorPlan31_22_2 : List (List Nat) :=
  [[0, 137438955009], [0, 68719476837], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [0, 68719476802], [], [0, 68719476852], [0, 137438955330], [], [], [0, 68719476801], [], [0, 137438954049], [0, 137438954529], [0, 137438955329], [], [], [], [], [], [0, 68719476834], [], [], [], [0, 68719476834], [], [0, 68719476834], [0, 137438954850], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [0, 137438955041], [0, 68719476802], [], [0, 68719476852], [0, 137438955044], [], [], [0, 68719476801], [0, 206158455361], [0, 137438955329], [], [], [], [], [0, 68719476836], [0, 137438955074], [0, 137438955334], [0, 137438955073], [], [], [], [0, 137438954594], [0, 137438955044], [0, 206158460002], [0, 206158440001], [], [], [], [], []]

private def exteriorPlan31_22_3 : List (List Nat) :=
  [[], [], [], [], [0, 68719476849], [], [], [0, 137438954865], [0, 206158456177], [], [0, 137438954865], [0, 206158456177], [], [0, 68719476849], [0, 206158447985], [], [], [0, 68719476849], [], [], [0, 137438954865], [0, 206158456177], [], [0, 137438954865], [0, 206158456177], [], [0, 68719476849], [0, 206158447985], [0, 137438955282], [0, 68719476802], [0, 137438954609], [], [0, 137438955284], [], [0, 137438955284], [0, 206158439537], [], [], [], [], [], [0, 68719476834], [], [], [0, 68719476849], [], [0, 68719476834], [], [0, 137438954865], [0, 206158456177], [], [0, 68719476849], [0, 206158447985], [0, 137438955041], [0, 68719476802], [0, 137438954609], [], [0, 137438955284], [], [0, 137438955284], [0, 206158455361], [], [], []]

private def exteriorPlan31_22_4 : List (List Nat) :=
  [[], [0, 68719476836], [0, 137438955074], [0, 206158455921], [0, 206158459206], [], [], [], [0, 137438954594], [0, 137438955044], [0, 206158455921], [0, 206158459206], [], [], [], [], [], [], [], [], [], [], [0, 68719476850], [], [], [0, 137438954866], [0, 206158456178], [], [0, 137438954866], [0, 206158456178], [], [0, 68719476850], [0, 206158447986], [], [], [0, 68719476850], [], [], [0, 137438954866], [0, 206158456178], [], [0, 137438954866], [0, 206158456178], [], [0, 68719476850], [0, 206158447986], [0, 137438955297], [0, 68719476802], [], [0, 137438954610], [0, 137438955300], [], [], [0, 68719476801], [0, 206158459457], [0, 206158440257], [0, 137438955302], [], [], [], [], [0, 68719476836], [0, 137438955300], [0, 206158455922]]

private def exteriorPlan31_22_5 : List (List Nat) :=
  [[0, 137438955073], [0, 206158459492], [], [], [], [], [], [], [0, 137438954097], [], [], [], [0, 137438955297], [0, 206158452513], [], [0, 137438955297], [0, 206158447985], [], [], [0, 137438955297], [0, 206158452513], [], [0, 137438955297], [0, 206158447985], [0, 206158447217], [0, 137438954609], [0, 206158446962], [0, 206158455409], [], [], [], [], [0, 68719476836], [0, 206158447217], [0, 206158455921], [0, 206158459206], [0, 206158455409], [], [], [], [], [], [], [], [], [], [0, 68719476854], [], [], [0, 68719476854], [], [0, 68719476854], [], [0, 137438955125], [0, 137438955350], [], [0, 68719476820], [0, 206158456660], [], [0, 68719476854], [], [], [0, 68719476854], []]

private def exteriorPlan31_22_6 : List (List Nat) :=
  [[0, 68719476854], [], [0, 137438955125], [0, 137438955350], [], [0, 68719476820], [0, 206158456660], [0, 68719476802], [0, 137438955124], [], [], [0, 68719476801], [], [0, 137438954049], [0, 137438954529], [0, 206158456641], [], [], [], [0, 137438955362], [0, 68719476802], [0, 206158448482], [], [], [0, 68719476801], [0, 206158455361], [0, 206158456641], [], [], [], [0, 137438955364], [], [0, 137438955124], [0, 206158460482], [0, 206158460481], [], [], [0, 137438955364], [0, 206158460002], [0, 206158460481], [], [], [], [0, 137438955121], [0, 206158456596], [], [0, 206158440049], [0, 206158456596], [], [], [0, 206158448241], [0, 206158456596], [], [0, 206158448241], [], [0, 206158460481], [], [0, 206158440001], [], [0, 206158440001], [], [0, 206158455841], [], [0, 206158448161]]

private def exteriorPlan31_22_7 : List (List Nat) :=
  [[], [0, 206158459937], [0, 412457849889], [], [], [], [], [], [], [0, 137438955122], [0, 68719476802], [0, 137438955124], [], [], [0, 68719476801], [0, 206158459457], [0, 206158456641], [], [], [], [], [], [0, 137438955122], [], [], [0, 137438955362], [0, 206158452578], [], [0, 137438955362], [0, 206158447986], [0, 206158460449], [0, 206158460452], [0, 206158455412], [], [], [0, 68719476801], [0, 206158455361], [0, 206158456641], [], [], [0, 206158448242], [0, 206158460481], [], [0, 206158459492], [0, 206158460481], [], [], [], [0, 137438955121], [0, 206158446962], [0, 206158455409], [], [], [0, 206158448241], [0, 206158456596], [], [0, 206158448241], [], [0, 206158448241], [], [0, 206158448241], [], [0, 206158440001], []]

private def exteriorPlan31_22_8 : List (List Nat) :=
  [[0, 206158455841], [], [0, 206158448161], [], [0, 412457836869], [0, 412457849889], [], [], [], [], [], [], [], [], [0, 68719476803], [], [0, 137438954306], [0, 206158443553], [0, 137438955331], [], [], [], [0, 137438954305], [0, 206158443538], [], [0, 137438954049], [0, 206158443553], [0, 137438955329], [], [], [], [0, 68719476803], [0, 206158455363], [0, 137438955331], [], [], [], [0, 137438954305], [0, 137438955041], [0, 206158455361], [0, 137438955329], [], [0, 137438955075], [0, 206158443618], [], [], [], [], [], [0, 68719476803], [], [0, 137438954306], [0, 206158443553], [0, 206158443633], [0, 206158459203], [], [], [], [0, 68719476803], [0, 206158455363], [0, 206158443633], [0, 206158459203], [], [0, 137438955075]]

private def exteriorPlan31_22_9 : List (List Nat) :=
  [[0, 206158443618], [], [], [], [], [], [], [0, 68719476803], [0, 206158459459], [0, 206158443634], [], [], [], [0, 137438954305], [0, 137438955297], [0, 206158459457], [0, 206158440257], [0, 137438955302], [], [0, 137438955075], [], [0, 206158459492], [], [0, 206158459492], [], [0, 206158440001], [0, 206158455361], [], [], [], [], [], [0, 68719476803], [0, 206158447217], [0, 206158443633], [0, 206158459203], [0, 206158455409], [], [0, 137438955075], [0, 206158455409], [], [], [], [], [], [], [], [0, 68719476803], [], [0, 137438954306], [0, 206158443553], [0, 206158456643], [], [], [], [0, 137438954305], [0, 206158443538], [], [0, 137438954049], [0, 206158443553], [0, 206158456641], [], [], []]

private def exteriorPlan31_22_10 : List (List Nat) :=
  [[0, 137438955362], [0, 206158455363], [0, 206158448482], [], [], [0, 137438955362], [0, 206158455361], [0, 206158456641], [0, 206158460483], [], [], [], [0, 137438955121], [0, 206158459203], [], [0, 206158440049], [0, 206158459203], [0, 206158460483], [], [], [], [], [], [], [0, 137438955122], [0, 206158459459], [0, 206158443634], [], [], [0, 137438955122], [0, 206158459457], [0, 206158456641], [], [], [], [0, 68719476803], [0, 206158455363], [0, 206158456643], [], [], [], [0, 137438954305], [0, 206158460449], [0, 206158455361], [0, 206158456641], [0, 206158460483], [], [], [], [0, 137438955121], [0, 206158456596], [0, 206158455409], [], [], [0, 206158448241], [], [0, 206158459203], [0, 206158456641], [], [0, 206158448241], [], [0, 206158459203], [0, 206158443633], []]

private def exteriorPlan31_22_11 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 68719476785], [], [], [0, 137438954256], [0, 68719476768], [], [0, 206158463760], [0, 68719476768], [0, 68719476837], [], [], [0, 68719476832], [0, 137438955009], [0, 68719476837], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [], [], [], [], [], [0, 68719476785], [], [0, 68719476870], [0, 206158456881], [0, 68719476837], [], [], [0, 68719476832], [0, 137438955009], [0, 68719476837], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [0, 137438954258], [0, 68719476802], [], [0, 68719476852], [0, 137438955330], [], [0, 137438954515], [0, 206158459923], [], [], [], []]

private def exteriorPlan31_22_12 : List (List Nat) :=
  [[], [0, 68719476834], [], [], [], [0, 68719476834], [], [0, 68719476834], [0, 137438954850], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [0, 137438955041], [0, 68719476802], [], [0, 68719476852], [0, 137438955044], [], [0, 137438954515], [0, 206158459923], [], [], [], [], [0, 68719476836], [0, 137438955074], [0, 137438955334], [0, 206158455827], [], [], [], [0, 137438954594], [0, 137438955044], [0, 206158460002], [0, 206158455827], [], [], [], [], [0, 137438955283], [0, 206158448403], [], [0, 137438954515], [0, 206158459923], [], [], [0, 137438955283], [0, 206158448403], [], [0, 137438954515], [0, 206158459923], [], [], [], [0, 137438955283], [0, 206158455921], [0, 206158455827], [], [], [0, 137438955283], [0, 206158455921], [0, 206158455827], []]

private def exteriorPlan31_22_13 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [0, 68719476850], [], [], [0, 137438954866], [0, 206158456178], [], [0, 137438954866], [0, 206158456178], [], [0, 68719476850], [0, 206158447986], [], [], [0, 68719476850], [], [], [0, 137438954866], [0, 206158456178], [], [0, 137438954866], [0, 206158456178], [], [0, 68719476850], [0, 206158447986], [0, 137438955297], [0, 68719476802], [], [0, 137438954610], [0, 137438955300], [], [0, 137438954515], [0, 206158459923], [0, 137438955302], [], [], [], [], [0, 68719476836], [0, 137438955300], [0, 206158455922], [0, 206158455827], [0, 206158459492], [], [], [0, 206158442866], [], [0, 206158455409], [], [0, 137438954515], [0, 206158448403], [], [0, 206158442866], [], [0, 206158455409], [0, 206158455827]]

private def exteriorPlan31_22_14 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [0, 68719476854], [], [], [0, 68719476854], [], [0, 68719476854], [], [0, 137438955125], [0, 137438955350], [], [0, 68719476820], [0, 206158456660], [0, 137438954258], [0, 68719476802], [0, 137438955124], [], [0, 137438954515], [0, 206158456641], [], [], [], [0, 137438955362], [0, 68719476802], [0, 206158448482], [], [0, 137438954515], [0, 206158456641], [], [], [], [0, 137438955364], [], [0, 137438955124], [0, 206158460482], [0, 206158460481], [], [], [0, 137438955364], [0, 206158460002], [0, 206158460481], [0, 206158456595], [], [], [], [], [], [], [0, 137438955122], [0, 68719476802], [0, 137438955124], [], [0, 137438954515], [0, 206158456641], [], []]

private def exteriorPlan31_22_15 : List (List Nat) :=
  [[], [], [], [0, 137438955122], [], [], [0, 137438955362], [0, 206158452578], [], [0, 137438955362], [0, 206158447986], [0, 206158460449], [0, 206158460452], [0, 206158455412], [], [0, 137438954515], [0, 206158456641], [], [], [0, 206158448242], [0, 206158455827], [], [0, 206158459492], [0, 206158455827], [0, 206158456595], [], [], [], [], [], [], [], [0, 137438954545], [0, 206158459953], [], [], [], [0, 137438954545], [0, 206158447378], [0, 206158439473], [0, 206158459953], [], [], [0, 137438954545], [0, 206158459953], [], [], [], [0, 137438954545], [0, 206158447378], [0, 206158455361], [0, 206158459953], [0, 206158455857], [], [0, 206158459188], [], [], [0, 206158455857], [0, 206158455827], [], [0, 206158455857], [0, 206158455827], [], []]

private def exteriorPlan31_22_16 : List (List Nat) :=
  [[], [], [], [0, 137438954545], [0, 206158459953], [], [], [], [0, 137438954545], [0, 206158447378], [0, 206158459457], [0, 206158459953], [0, 137438955302], [0, 206158455857], [], [], [], [0, 206158459188], [], [0, 206158446962], [], [0, 206158446962], [], [0, 206158439473], [], [], [0, 206158447378], [], [0, 206158459922], [], [], [], [], [0, 206158443553], [0, 412454508321], [0, 412371743248], [0, 412423234609], [], [], [0, 68719476832], [0, 412358099728], [0, 412357838176], [], [0, 206158447378], [], [0, 206158459922], [], [], [], [], [0, 206158443553], [0, 412426127137], [0, 412371743248], [0, 412423234609], [], [], [0, 68719476832], [0, 412358099728], [0, 412357838176], [], [0, 206158455409], [], [0, 206158459203], [0, 206158455412]]

private def exteriorPlan31_22_17 : List (List Nat) :=
  [[], [], [0, 206158455857], [0, 206158455827], [], [0, 206158455857], [0, 206158455827], [], [], [], [], [], [], [0, 137438954545], [0, 206158459953], [], [], [], [0, 137438954545], [0, 206158447378], [0, 206158439473], [0, 206158459953], [], [], [0, 137438954545], [0, 206158459953], [], [], [0, 137438955362], [0, 206158455361], [0, 206158459953], [0, 206158460483], [], [0, 206158456595], [], [0, 206158456595], [], [], [0, 206158448241], [], [0, 206158440049], [], [0, 206158439473], [], [0, 206158455841], [0, 412457845522], [], [0, 206158459203], [], [0, 206158443618], [], [0, 206158439473], [], [0, 206158455826], [0, 412457845522], [], [], [], [], [], [0, 137438954545], [0, 206158459953], [], []]

private def exteriorPlan31_22_18 : List (List Nat) :=
  [[0, 137438955122], [0, 206158459457], [0, 206158456641], [], [], [0, 137438954545], [0, 206158459953], [], [], [], [0, 137438954545], [0, 206158460449], [0, 206158455361], [0, 206158456641], [], [0, 206158455857], [], [0, 206158455857], [], [0, 206158460481], [], [], [0, 206158440001], [], [0, 206158456609], [0, 412457530417], [], [0, 206158439473], [], [0, 206158455841], [0, 412457837617], [], [0, 206158456595], [], [0, 206158456595], [], [], [0, 206158448241], [], [0, 206158448241], [], [0, 206158439473], [], [0, 206158455841], [0, 412457837617], [], [], [0, 206158446962], [], [], [0, 206158455857], [0, 412457837617], [], [0, 206158455315], [0, 412457837587], [], [], [0, 206158440001], [], [0, 206158455826], [0, 412457845522], [], [], [0, 206158455857]]

private def exteriorPlan31_22_19 : List (List Nat) :=
  [[0, 412457837617], [], [0, 206158455315], [0, 412457845267], [], [], [], [], [], [], [], [], [], [], [], [], [0, 68719476835], [], [], [], [0, 68719476835], [], [0, 68719476835], [], [], [0, 137438954851], [0, 206158444640], [0, 206158444033], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [], [0, 68719476835], [], [], [], [0, 68719476835], [], [0, 68719476835], [], [0, 68719476769], [0, 206158444033], [0, 68719476853], [], [0, 68719476820], [0, 137438955348], [0, 68719476802], [], [0, 68719476852], [0, 137438955330], [], [], [0, 68719476801], [], [0, 137438954049], [0, 137438954529], [0, 137438955329], [], [], [], [], [0, 137438954338], [0, 206158444065]]

private def exteriorPlan31_22_20 : List (List Nat) :=
  [[0, 68719476802], [], [0, 68719476852], [0, 206158447203], [], [], [0, 68719476801], [0, 206158455361], [0, 137438955329], [], [], [], [0, 137438954595], [0, 206158460003], [0, 206158444097], [], [], [0, 137438954595], [0, 206158460002], [0, 206158444097], [], [], [], [], [], [], [], [0, 68719476835], [], [], [0, 68719476849], [], [0, 68719476835], [], [0, 137438954865], [0, 206158456177], [], [0, 68719476849], [0, 206158447985], [0, 137438955282], [0, 68719476802], [0, 137438954609], [], [0, 137438955284], [], [0, 137438955284], [0, 206158439537], [], [], [], [], [0, 137438954338], [0, 206158444065], [0, 68719476802], [0, 137438954609], [], [0, 137438955284], [], [0, 137438955284], [0, 206158455361], [], [], [], [0, 137438954595]]

private def exteriorPlan31_22_21 : List (List Nat) :=
  [[0, 206158455921], [0, 206158444097], [], [], [0, 137438954595], [0, 206158455921], [0, 206158444097], [], [], [], [], [], [], [], [], [0, 68719476835], [], [], [0, 68719476850], [], [0, 68719476835], [], [0, 137438954866], [0, 206158456178], [], [0, 68719476850], [0, 206158447986], [0, 137438955297], [0, 68719476802], [], [0, 137438954610], [0, 137438955300], [], [], [0, 68719476801], [0, 206158459457], [0, 206158440257], [0, 206158459491], [], [], [], [0, 137438954595], [0, 206158455922], [0, 206158444097], [0, 206158459491], [], [], [], [], [], [], [0, 137438954097], [], [0, 68719476835], [], [], [0, 137438955297], [0, 206158452513], [], [0, 137438955297], [0, 206158447985], [0, 206158447217], [0, 137438954609], [0, 206158446962]]

private def exteriorPlan31_22_22 : List (List Nat) :=
  [[0, 206158455409], [], [], [], [0, 137438954595], [0, 206158455921], [0, 206158444097], [0, 206158459491], [], [], [], [], [], [], [0, 137438955363], [0, 206158448483], [], [0, 137438955363], [0, 206158456641], [], [], [0, 137438955363], [0, 206158448482], [], [0, 137438955363], [0, 206158456641], [], [], [], [0, 137438954595], [0, 206158460003], [0, 206158444097], [], [], [0, 137438954595], [0, 206158460002], [0, 206158444097], [0, 206158444145], [], [], [], [0, 206158444146], [0, 206158459491], [], [0, 206158444146], [0, 206158459491], [0, 206158444145], [], [], [], [], [], [], [0, 137438955060], [0, 206158455617], [], [0, 206158447458], [0, 206158455617], [], [], [], [], [0, 137438955060], [0, 206158455618]]

private def exteriorPlan31_22_23 : List (List Nat) :=
  [[0, 206158460003], [0, 206158455617], [], [], [0, 206158447458], [0, 206158460002], [0, 206158440001], [], [], [], [0, 137438955060], [0, 206158455617], [], [0, 206158447458], [0, 206158455617], [], [], [], [], [0, 137438955060], [0, 206158455618], [0, 206158455921], [0, 206158455617], [], [], [0, 206158447458], [0, 206158443633], [0, 206158459203], [], [], [], [], [0, 137438955060], [0, 206158455617], [0, 206158459491], [], [], [], [], [0, 137438955060], [0, 206158455618], [0, 206158455922], [0, 206158455617], [0, 206158459491], [], [], [], [0, 137438955060], [0, 206158455617], [0, 206158455409], [], [], [], [], [0, 137438955060], [0, 206158447217], [0, 206158455921], [0, 206158455617], [], [0, 206158455409], [], [0, 206158459203], [], []]

private def exteriorPlan31_22_24 : List (List Nat) :=
  [[0, 206158440001], [], [0, 206158455617], [0, 412457584417], [], [0, 206158440001], [], [0, 206158455841], [0, 412457584417], [], [], [], [0, 206158460468], [0, 206158460483], [], [], [], [0, 206158444145], [0, 206158455617], [], [0, 206158440049], [], [0, 206158447458], [], [0, 206158440049], [], [0, 206158439537], [], [0, 206158455361], [0, 412457584402], [], [], [0, 206158444145], [], [0, 206158460481], [], [], [0, 206158444097], [0, 206158443538], [0, 206158439537], [], [0, 206158440049], [], [0, 206158460481], [], [0, 206158440001], [], [0, 206158440001], [], [], [], [0, 206158459937], [0, 412408493089], [0, 412405163794], [0, 412457584402], [], [], [], [], [0, 206158460468], [0, 206158455617], [], [0, 206158460468], [0, 206158455617]]

private def exteriorPlan31_22_25 : List (List Nat) :=
  [[], [], [], [0, 206158448242], [], [0, 206158448242], [], [0, 206158444098], [0, 206158443553], [0, 206158444097], [], [], [0, 206158460483], [], [0, 206158447458], [], [], [], [0, 206158447458], [], [0, 206158460482], [], [0, 206158455618], [0, 412358099808], [], [0, 206158447458], [], [0, 206158460482], [0, 412457583986], [0, 206158443553], [0, 206158444097], [], [], [], [0, 206158444145], [0, 206158455617], [], [0, 206158444145], [], [0, 206158456596], [], [0, 206158447458], [], [0, 206158440257], [], [0, 206158456609], [0, 412457584417], [], [], [0, 206158444145], [], [], [0, 206158448241], [], [0, 206158444097], [], [0, 206158455841], [0, 412457583217], [], [0, 206158440257], [], [0, 206158440257], [], [0, 206158455841]]

private def exteriorPlan31_22_26 : List (List Nat) :=
  [[0, 412457584417], [], [0, 206158444145], [], [], [0, 206158448241], [], [0, 206158440001], [], [], [0, 206158448161], [0, 412405163809], [0, 412457583217], [], [], [0, 206158440001], [], [], [0, 206158448161], [0, 412405163809], [0, 412457584417], [], [0, 206158440001], [], [], [], [], [0, 206158455841], [0, 412341125984], [0, 412408493089], [0, 412405163809], [0, 412457584417], [], [], [], [], [], [], [], [0, 137438955057], [0, 206158455572], [], [0, 206158439985], [0, 206158455572], [], [], [0, 206158448177], [0, 206158455827], [], [0, 206158448177], [], [0, 206158448177], [0, 206158460002], [0, 206158459190], [], [], [], [], [0, 137438955057], [0, 206158455572], [0, 206158459491], [], [], [0, 206158448177]]

private def exteriorPlan31_22_27 : List (List Nat) :=
  [[0, 206158455827], [0, 206158459491], [], [0, 206158459190], [], [0, 206158459190], [], [0, 206158448177], [], [0, 206158459491], [], [0, 206158446962], [], [], [0, 206158455361], [0, 412457572162], [], [0, 206158455315], [0, 412457660947], [], [], [0, 206158460465], [], [], [0, 206158456595], [], [], [0, 206158460465], [0, 206158448482], [0, 206158455572], [], [], [0, 206158448177], [], [0, 206158455572], [], [0, 206158448403], [0, 206158442818], [], [0, 206158448177], [], [], [0, 137438954594], [0, 206158459202], [], [0, 206158448482], [], [0, 206158439985], [], [], [0, 206158448402], [0, 412405424914], [0, 412457572162], [], [], [], [], [0, 206158460465], [0, 206158455572], [], [0, 206158460465], [0, 206158455572], [], []]

private def exteriorPlan31_22_28 : List (List Nat) :=
  [[0, 206158448177], [], [0, 206158448177], [], [0, 206158448177], [], [0, 206158440257], [], [0, 206158455841], [0, 412457571442], [], [0, 206158448177], [], [0, 206158448177], [], [0, 206158448177], [], [0, 206158439985], [], [], [0, 206158448161], [0, 412405409329], [0, 412457845267], [], [], [0, 206158456595], [], [], [], [], [0, 206158439985], [], [0, 206158456609], [], [], [0, 206158460449], [0, 412457570933], [], [0, 206158460449], [0, 412389680689], [0, 206158447217], [0, 206158448403], [0, 206158455572], [], [], [0, 206158448177], [], [0, 206158446962], [], [0, 206158446962], [], [0, 206158440257], [], [0, 206158455570], [0, 412457572162], [], [0, 206158448177], [], [0, 206158459492], [], [0, 206158448482], [], [], []]

private def exteriorPlan31_22_29 : List (List Nat) :=
  [[0, 206158448177], [0, 412405409329], [0, 412457572162], [], [], [0, 206158447123], [0, 412405424659], [0, 412457845267], [], [], [], [], [], [], [0, 137438955057], [0, 206158455617], [], [0, 206158439985], [0, 206158455617], [], [0, 206158455857], [], [0, 206158439985], [], [], [0, 206158439985], [], [0, 206158439473], [], [0, 206158455841], [], [0, 206158448161], [], [0, 412457570885], [0, 412439819809], [0, 206158459953], [0, 206158459190], [], [], [], [], [0, 137438955057], [0, 206158455617], [], [], [0, 137438954545], [0, 206158459953], [0, 206158455617], [], [0, 206158455857], [], [0, 206158448177], [], [0, 206158459492], [0, 206158459953], [], [0, 206158459190], [], [0, 206158459190], [], [], [0, 206158448177], [], [0, 206158448177]]

private def exteriorPlan31_22_30 : List (List Nat) :=
  [[], [0, 206158439473], [], [0, 206158455841], [0, 412457584417], [], [0, 206158459188], [], [], [0, 206158439985], [], [0, 206158455570], [0, 412457584402], [], [], [0, 206158455857], [0, 412457530417], [], [0, 206158459174], [0, 412457583127], [], [], [0, 206158460465], [], [], [0, 206158459190], [], [0, 206158447458], [], [0, 206158447458], [], [0, 206158447458], [], [0, 206158439473], [], [0, 206158455570], [0, 412457845522], [], [], [], [0, 206158448177], [], [0, 206158448177], [0, 206158439473], [], [0, 206158459188], [], [], [], [0, 206158455857], [], [0, 206158448177], [], [0, 206158459953], [0, 412457849905], [0, 206158447378], [0, 206158455618], [], [], [0, 206158448177], [], [0, 206158439985], [], [0, 206158439473]]

private def exteriorPlan31_22_31 : List (List Nat) :=
  [[], [], [0, 206158448161], [0, 412405424914], [0, 412457845522], [], [0, 206158459188], [], [0, 206158447458], [], [0, 206158439473], [], [], [], [0, 206158459922], [0, 412408493089], [0, 412405424914], [0, 412457845522], [], [], [], [], [0, 206158460465], [0, 206158455617], [], [0, 206158460465], [], [0, 206158460465], [], [0, 206158447458], [], [0, 206158439473], [], [0, 206158456609], [0, 412457584417], [], [], [0, 206158448177], [], [0, 206158460465], [], [0, 206158440257], [], [0, 206158439473], [], [0, 206158455841], [0, 412457584417], [], [0, 206158448177], [], [0, 206158460465], [], [], [0, 206158439985], [], [], [0, 206158448161], [0, 412405163809], [0, 412457584417], [], [0, 206158439473], [], [], []]

private def exteriorPlan31_22_32 : List (List Nat) :=
  [[0, 206158459937], [0, 412408493089], [0, 412405163809], [0, 412457584417], [], [], [], [], [0, 137438955060], [], [0, 137438954610], [0, 206158447217], [0, 206158455572], [], [], [0, 206158459188], [0, 206158455412], [], [0, 206158455572], [], [0, 206158447458], [], [], [0, 206158455361], [0, 412457837617], [], [0, 206158455316], [0, 412457572132], [], [], [], [0, 206158448177], [], [0, 206158448177], [], [0, 206158439473], [], [0, 206158455841], [0, 412457584417], [], [], [0, 206158446962], [], [0, 206158439473], [], [0, 206158455570], [0, 412457833282], [], [0, 206158446962], [], [0, 206158439473], [], [0, 206158455570], [0, 412457845522], [], [], [0, 206158448177], [], [0, 206158448177], [], [0, 206158439473], [], [], [0, 206158448161]]

private def exteriorPlan31_22_33 : List (List Nat) :=
  [[0, 412405163809], [0, 412457584417], [], [], [0, 206158447458], [], [], [], [0, 206158448177], [0, 412405102129], [0, 412457837617], [], [], [0, 206158455316], [0, 412420764229], [0, 412457572132], [], [], [0, 206158439985], [], [], [0, 206158447378], [0, 412405424914], [0, 412457845522], [], [], [], [], [], [0, 206158455857], [0, 412337074784], [0, 412408489009], [0, 412405409329], [0, 412457837617], [], [], [], [], [0, 206158455316], [0, 412387209824], [0, 412408493089], [0, 412420764229], [], [0, 412457572132], [0, 412457584417, 412457845522, 412457845267, 412457572132, 412405163809, 412420764229, 412436803909, 412457584417]]

private def exteriorPlan31_22 : List (List Nat) := [exteriorPlan31_22_0, exteriorPlan31_22_1, exteriorPlan31_22_2, exteriorPlan31_22_3, exteriorPlan31_22_4, exteriorPlan31_22_5, exteriorPlan31_22_6, exteriorPlan31_22_7, exteriorPlan31_22_8, exteriorPlan31_22_9, exteriorPlan31_22_10, exteriorPlan31_22_11, exteriorPlan31_22_12, exteriorPlan31_22_13, exteriorPlan31_22_14, exteriorPlan31_22_15, exteriorPlan31_22_16, exteriorPlan31_22_17, exteriorPlan31_22_18, exteriorPlan31_22_19, exteriorPlan31_22_20, exteriorPlan31_22_21, exteriorPlan31_22_22, exteriorPlan31_22_23, exteriorPlan31_22_24, exteriorPlan31_22_25, exteriorPlan31_22_26, exteriorPlan31_22_27, exteriorPlan31_22_28, exteriorPlan31_22_29, exteriorPlan31_22_30, exteriorPlan31_22_31, exteriorPlan31_22_32, exteriorPlan31_22_33].flatten

private def exteriorPlan31_23_0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [], [0], [], [0, 68719476737], [0, 137438954753], [], [0], [0, 137438954241], [], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [], [], [], [0], [0, 137438954514], [], [0], [0, 206158431553], [0, 137438955041], [], [], [0, 137438954000], [0, 137438955041], [0, 137438954753], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [0, 137438954755], [0, 137438954241], [], [], [], [0], [], [0, 68719476737], [0, 137438955344], []]

private def exteriorPlan31_23_1 : List (List Nat) :=
  [[0], [0, 137438954241], [], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [0, 137438955344], [], [], [0, 137438954000], [0, 137438955041], [0, 137438955344], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [0, 137438955344], [0, 137438954241], [], [], [], [], [0, 68719476849], [0, 137438955280], [], [0, 68719476849], [0, 137438954241], [], [], [], [], [0, 137438955282], [0, 137438955041], [], [0, 137438955282], [0, 137438955041], [0, 137438955280], [], [], [], [0, 137438955282], [0, 137438955041], [0, 137438954755], [0, 137438954241], [0, 137438954865], [], [], [], []]

private def exteriorPlan31_23_2 : List (List Nat) :=
  [[], [], [], [0, 68719476833], [0, 137438954081], [], [0, 68719476833], [0, 137438954081], [0, 137438955024], [], [], [], [0, 68719476833], [0, 137438954081], [0, 137438954755], [0, 137438954241], [], [], [], [], [0, 137438955026], [0, 137438955041], [], [0, 137438955026], [0, 137438955041], [0, 137438955024], [], [], [], [0, 137438955026], [0, 137438955041], [0, 137438954755], [0, 137438954241], [], [], [], [], [], [0, 68719476833], [0, 137438954081], [0, 137438955344], [0, 137438955024], [], [], [], [0, 68719476833], [0, 137438954081], [0, 137438955344], [0, 137438954241], [], [], [], [], [0, 137438955026], [0, 137438955041], [0, 137438955344], [0, 137438955024], [], [], [], [0, 137438955026], [0, 137438955041], [0, 137438955344], [0, 137438954241]]

private def exteriorPlan31_23_3 : List (List Nat) :=
  [[0, 137438955286], [], [], [], [], [], [], [0], [], [0, 68719476737], [0, 137438955088], [], [0], [0, 137438954241], [], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [0, 137438955088], [], [], [0, 137438954000], [0, 137438955041], [0, 137438955088], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [0, 137438955088], [0, 137438954241], [0, 137438955350], [], [], [], [], [0, 68719476849], [0, 137438955280], [], [0, 68719476849], [0, 137438954241], [], [], [], [], [0, 137438955282], [0, 137438955041], [0, 137438955088], [0, 137438955280], []]

private def exteriorPlan31_23_4 : List (List Nat) :=
  [[], [], [0, 137438955282], [0, 137438955041], [0, 137438955088], [0, 137438954241], [0, 137438954865], [0, 137438954849], [], [], [], [], [], [], [], [0, 68719476785], [0, 137438954256], [], [0, 137438953776], [0, 137438954241], [], [], [], [], [0, 137438954258], [0, 137438955041], [], [0, 137438954258], [0, 137438955041], [0, 137438954256], [], [0, 137438953776], [0, 137438954241], [], [], [], [0, 68719476785], [0, 137438954256], [], [0, 137438953776], [0, 137438954241], [], [], [], [], [0, 137438954258], [0, 137438955041], [0, 137438955344], [0, 137438954256], [], [0, 137438953776], [0, 137438954241], [0, 137438955283], [0, 137438955027], [], [], [], [], [], [], [0, 68719476785], [0, 137438954256], [], [0, 137438953776]]

private def exteriorPlan31_23_5 : List (List Nat) :=
  [[0, 137438954241], [], [], [], [], [0, 137438954258], [0, 137438955041], [0, 137438955088], [0, 137438954256], [], [0, 137438953776], [0, 137438954241], [0, 137438955350], [0, 137438955283], [0, 137438954849], [], [], [], [], [], [], [], [], [0, 68719476817], [0, 137438954768], [], [0, 68719476817], [0, 137438954241], [], [], [], [], [0, 137438954770], [0, 137438955041], [0, 137438953808], [0, 137438954768], [], [], [], [0, 137438954770], [0, 137438955041], [0, 137438953808], [0, 137438954241], [0, 137438955345], [0, 137438955285], [0, 137438955029], [], [0, 137438955089], [], [], [0, 137438954849], [0, 137438955345], [], [0, 137438954849], [0, 137438955345], [], [0, 137438954771], [], [0, 137438955089], [], [], [0, 137438954849], [0, 137438955345], [0, 137438955283]]

private def exteriorPlan31_23_6 : List (List Nat) :=
  [[], [], [], [], [], [], [], [], [], [0], [], [0, 68719476737], [0, 137438954753], [], [0], [0, 137438954241], [], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [], [], [], [0], [0, 137438954514], [], [0], [0, 206158431553], [0, 137438955041], [], [], [0, 137438954000], [0, 137438955041], [0, 137438954753], [], [0, 137438955312], [0, 137438954241], [0, 137438954867], [0, 137438954353], [], [], [], [], [], [], [], [0, 68719476833], [0, 137438954081], [], [0, 68719476833], [0, 137438954081], [0, 137438955024], [], [0, 137438955312], [0, 137438954241], []]

private def exteriorPlan31_23_7 : List (List Nat) :=
  [[], [], [], [0, 137438955026], [0, 137438955041], [], [0, 137438955026], [0, 137438955041], [0, 137438955024], [], [0, 137438955312], [0, 137438954241], [0, 137438954867], [0, 137438954353], [], [], [], [], [], [], [0], [], [0, 68719476737], [0, 137438955088], [], [0], [0, 137438954241], [], [], [], [], [], [], [0], [0, 137438954514], [], [0], [0, 137438954817], [0, 137438955041], [0, 137438955088], [], [], [0, 137438954000], [0, 137438955041], [0, 137438955088], [], [0, 137438955312], [0, 137438954241], [0, 137438954867], [0, 137438954353], [0, 137438954849], [], [], [], [0, 137438955313], [], [0, 137438955313], [0, 137438954865], [], [0, 137438955313], [], [0, 137438955313], [0, 137438954865], []]

private def exteriorPlan31_23_8 : List (List Nat) :=
  [[], [0, 137438955313], [], [0, 137438955313], [0, 137438954865], [0, 137438954849], [], [], [], [], [], [], [], [], [0, 68719476817], [0, 137438954768], [], [0, 137438955312], [0, 137438954241], [], [], [], [], [0, 137438954770], [0, 137438955041], [0, 137438953808], [0, 137438954768], [], [0, 137438955312], [0, 137438954241], [0, 137438955345], [0, 137438954353], [0, 137438955029], [], [0, 137438955089], [], [], [0, 137438954849], [0, 137438955345], [0, 137438954353], [], [], [], [0, 137438955313], [], [0, 137438955313], [0, 137438954865], [0, 137438955029], [], [0, 137438955089], [], [0, 137438955313], [], [0, 137438955285], [], [], [0, 137438954353], [0, 343598847792], [], [0, 343601010194], [0, 343605076272, 343598847792, 343599568688, 343603025712, 343604031792, 343605076272]]

private def exteriorPlan31_23 : List (List Nat) := [exteriorPlan31_23_0, exteriorPlan31_23_1, exteriorPlan31_23_2, exteriorPlan31_23_3, exteriorPlan31_23_4, exteriorPlan31_23_5, exteriorPlan31_23_6, exteriorPlan31_23_7, exteriorPlan31_23_8].flatten

def bfgExteriorPlan : Nat → Nat → Option (List (List Nat))
  | 27, 20 => some exteriorPlan27_20
  | 27, 21 => some exteriorPlan27_21
  | 28, 20 => some exteriorPlan28_20
  | 28, 21 => some exteriorPlan28_21
  | 28, 22 => some exteriorPlan28_22
  | 31, 22 => some exteriorPlan31_22
  | 31, 23 => some exteriorPlan31_23
  | _, _ => none

def bfgExteriorCheck (L r d cap need : Nat) (rules : List ContactRule)
    (options : List (Fin r×Fin r)) (plan : Option (List (List Nat))) : Bool :=
  match plan with
  | none => exteriorCheck L r d cap need rules options
  | some p => exteriorPlanCheck L r d cap need rules options p

theorem bfgExteriorCheck_sound {G : Graph r} (L d cap need : Nat)
    (rules : List ContactRule) (actual : Fin r→Nat)
    (degree : ∀ x, d≤G.degreeIn (List.finRange r) x+actual x)
    (high : ∀ x, actual x≤cap)
    (paths : ∀ length a b, 0<length → G.SimplePath length a b →
      PathContactBounds L rules actual length a b)
    (budget : need≤G.edgeCount+((List.finRange r).map actual).sum)
    (options : List (Fin r×Fin r)) (covers : (edgePairs r).Perm options)
    (plan : Option (List (List Nat)))
    (checked : bfgExteriorCheck L r d cap need rules options plan=true) :
    ∀ i j, ¬G.Adj i j := by
  cases plan with
  | none => exact exteriorCheck_sound L d cap need rules actual degree high paths budget options covers checked
  | some p => exact exteriorPlanCheck_sound L d cap need rules actual degree high paths budget options covers p checked

def bfgExteriorTest (n m : Nat) : Bool :=
  bfgExteriorCheck m (n-m) (bfgDegree n) (bfgRimCap m)
    (densityBound n+1-densityBound m) (bfgExteriorRules n m) (bfgExteriorOptions n m) (bfgExteriorPlan n m)

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem exteriorPass23_20 : bfgExteriorTest 23 20 = true := by decide +kernel

theorem exteriorPass23_21 : bfgExteriorTest 23 21 = true := by decide +kernel

theorem exteriorPass23_22 : bfgExteriorTest 23 22 = true := by decide +kernel

theorem exteriorPass23 (m : Nat) (lo : 20≤m) (hi : m<23) : bfgExteriorTest 23 m = true := by
  rcases (show m = 20 ∨ m = 21 ∨ m = 22 by omega) with rfl | rfl | rfl
  · exact exteriorPass23_20
  · exact exteriorPass23_21
  · exact exteriorPass23_22

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem exteriorPass24_20 : bfgExteriorTest 24 20 = true := by decide +kernel

theorem exteriorPass24_21 : bfgExteriorTest 24 21 = true := by decide +kernel

theorem exteriorPass24_22 : bfgExteriorTest 24 22 = true := by decide +kernel

theorem exteriorPass24_23 : bfgExteriorTest 24 23 = true := by decide +kernel

theorem exteriorPass24 (m : Nat) (lo : 20≤m) (hi : m<24) : bfgExteriorTest 24 m = true := by
  rcases (show m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 by omega) with rfl | rfl | rfl | rfl
  · exact exteriorPass24_20
  · exact exteriorPass24_21
  · exact exteriorPass24_22
  · exact exteriorPass24_23

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem exteriorPass25_20 : bfgExteriorTest 25 20 = true := by decide +kernel

theorem exteriorPass25_21 : bfgExteriorTest 25 21 = true := by decide +kernel

theorem exteriorPass25_22 : bfgExteriorTest 25 22 = true := by decide +kernel

theorem exteriorPass25_23 : bfgExteriorTest 25 23 = true := by decide +kernel

theorem exteriorPass25_24 : bfgExteriorTest 25 24 = true := by decide +kernel

theorem exteriorPass25 (m : Nat) (lo : 20≤m) (hi : m<25) : bfgExteriorTest 25 m = true := by
  rcases (show m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact exteriorPass25_20
  · exact exteriorPass25_21
  · exact exteriorPass25_22
  · exact exteriorPass25_23
  · exact exteriorPass25_24

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem exteriorPass26_20 : bfgExteriorTest 26 20 = true := by decide +kernel

theorem exteriorPass26_21 : bfgExteriorTest 26 21 = true := by decide +kernel

theorem exteriorPass26_22 : bfgExteriorTest 26 22 = true := by decide +kernel

theorem exteriorPass26_23 : bfgExteriorTest 26 23 = true := by decide +kernel

theorem exteriorPass26_24 : bfgExteriorTest 26 24 = true := by decide +kernel

theorem exteriorPass26_25 : bfgExteriorTest 26 25 = true := by decide +kernel

theorem exteriorPass26 (m : Nat) (lo : 20≤m) (hi : m<26) : bfgExteriorTest 26 m = true := by
  rcases (show m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exteriorPass26_20
  · exact exteriorPass26_21
  · exact exteriorPass26_22
  · exact exteriorPass26_23
  · exact exteriorPass26_24
  · exact exteriorPass26_25

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem exteriorPass27_20 : bfgExteriorTest 27 20 = true := by decide +kernel

theorem exteriorPass27_21 : bfgExteriorTest 27 21 = true := by decide +kernel

theorem exteriorPass27_22 : bfgExteriorTest 27 22 = true := by decide +kernel

theorem exteriorPass27_23 : bfgExteriorTest 27 23 = true := by decide +kernel

theorem exteriorPass27_24 : bfgExteriorTest 27 24 = true := by decide +kernel

theorem exteriorPass27_25 : bfgExteriorTest 27 25 = true := by decide +kernel

theorem exteriorPass27_26 : bfgExteriorTest 27 26 = true := by decide +kernel

theorem exteriorPass27 (m : Nat) (lo : 20≤m) (hi : m<27) : bfgExteriorTest 27 m = true := by
  rcases (show m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exteriorPass27_20
  · exact exteriorPass27_21
  · exact exteriorPass27_22
  · exact exteriorPass27_23
  · exact exteriorPass27_24
  · exact exteriorPass27_25
  · exact exteriorPass27_26

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem exteriorPass28_20 : bfgExteriorTest 28 20 = true := by decide +kernel

theorem exteriorPass28_21 : bfgExteriorTest 28 21 = true := by decide +kernel

theorem exteriorPass28_22 : bfgExteriorTest 28 22 = true := by decide +kernel

theorem exteriorPass28_23 : bfgExteriorTest 28 23 = true := by decide +kernel

theorem exteriorPass28_24 : bfgExteriorTest 28 24 = true := by decide +kernel

theorem exteriorPass28_25 : bfgExteriorTest 28 25 = true := by decide +kernel

theorem exteriorPass28_26 : bfgExteriorTest 28 26 = true := by decide +kernel

theorem exteriorPass28_27 : bfgExteriorTest 28 27 = true := by decide +kernel

theorem exteriorPass28 (m : Nat) (lo : 20≤m) (hi : m<28) : bfgExteriorTest 28 m = true := by
  rcases (show m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exteriorPass28_20
  · exact exteriorPass28_21
  · exact exteriorPass28_22
  · exact exteriorPass28_23
  · exact exteriorPass28_24
  · exact exteriorPass28_25
  · exact exteriorPass28_26
  · exact exteriorPass28_27

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem exteriorPass31_22 : bfgExteriorTest 31 22 = true := by decide +kernel

theorem exteriorPass31_23 : bfgExteriorTest 31 23 = true := by decide +kernel

theorem exteriorPass31_24 : bfgExteriorTest 31 24 = true := by decide +kernel

theorem exteriorPass31_25 : bfgExteriorTest 31 25 = true := by decide +kernel

theorem exteriorPass31_26 : bfgExteriorTest 31 26 = true := by decide +kernel

theorem exteriorPass31_27 : bfgExteriorTest 31 27 = true := by decide +kernel

theorem exteriorPass31_28 : bfgExteriorTest 31 28 = true := by decide +kernel

theorem exteriorPass31_29 : bfgExteriorTest 31 29 = true := by decide +kernel

theorem exteriorPass31_30 : bfgExteriorTest 31 30 = true := by decide +kernel

theorem exteriorPass31 (m : Nat) (lo : 22≤m) (hi : m<31) : bfgExteriorTest 31 m = true := by
  rcases (show m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exteriorPass31_22
  · exact exteriorPass31_23
  · exact exteriorPass31_24
  · exact exteriorPass31_25
  · exact exteriorPass31_26
  · exact exteriorPass31_27
  · exact exteriorPass31_28
  · exact exteriorPass31_29
  · exact exteriorPass31_30

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private theorem bfgExteriorTest_checked (n m : Nat) (orders : degreeThresholdOrder n)
    (large : 2*bfgDegree n≤m) (small : m<n) : bfgExteriorTest n m = true := by
  have ncases : n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=31 := by
    unfold degreeThresholdOrder at orders
    omega
  rcases ncases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exteriorPass23 m (by simpa [bfgDegree] using large) small
  · exact exteriorPass24 m (by simpa [bfgDegree] using large) small
  · exact exteriorPass25 m (by simpa [bfgDegree] using large) small
  · exact exteriorPass26 m (by simpa [bfgDegree] using large) small
  · exact exteriorPass27 m (by simpa [bfgDegree] using large) small
  · exact exteriorPass28 m (by simpa [bfgDegree] using large) small
  · exact exteriorPass31 m (by simpa [bfgDegree] using large) small
/-- The exterior of a longest cycle in the seven small minimal orders
is independent. The path tests retain the lower bounds on both contacts. -/
private theorem bfg_exterior_independent {G : Graph n} (h : MinimalDensityCounterexample G)
    (orders : degreeThresholdOrder n) (cycle : Fin m → Fin n)
    (large : 2*bfgDegree n≤m) (small : m<n)
    (inj : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) :
    ∀ x y, (∀ i, x≠cycle i) → (∀ i, y≠cycle i) → ¬ G.Adj x y := by
  classical
  have order : n≤31 := by unfold degreeThresholdOrder at orders; omega
  have bound : 10≤bfgDegree n := by unfold bfgDegree; split <;> omega
  have mLarge : 20≤m := by omega
  have hdeg := bfg_minimum h orders
  obtain ⟨out, nd, fresh, complete, perm, len⟩ := Graph.partition_around cycle inj
  let f := inList out
  let H := G.induced f
  let actual (i : Fin out.length) := G.neighbourCountOn cycle (f i)
  have size : out.length=n-m := by omega
  have hf : Function.Injective f := inList_injective out nd
  have degree (i : Fin out.length) :
      bfgDegree n≤H.degreeIn (List.finRange out.length) i+actual i := by
    have h := hdeg (f i)
    have eq : G.degreeIn (List.finRange n) (f i) =
        G.degreeIn out (f i)+G.neighbourCountOn cycle (f i) := by
      rw [←G.cycle_degree_eq_contacts,←G.degreeIn_append]
      exact perm.countP_eq _
    rw [eq] at h
    change bfgDegree n ≤ (G.induced f).degreeIn (List.finRange out.length) i+_
    rw [G.degreeIn_induced,map_finRange_inList]
    exact h
  have positive (i : Fin out.length) : 1≤actual i := by
    have low := degree i
    have up := H.degreeIn_le_pred_length (List.mem_finRange i)
    simp only [List.length_finRange] at up
    have cap : out.length ≤ bfgDegree n := by
      unfold bfgDegree at large ⊢
      split at large <;> split <;> omega
    omega
  have high (i : Fin out.length) : actual i ≤ bfgRimCap m :=
    bfgRimCap_sound cycle mLarge (by omega) inj rim longest h.restrictions.noCycle _ (fresh _ (inList_mem out i))
  have numeric := bfgExteriorRules_checked n m mLarge (by omega) orders
  have paths (l : Nat) (x y : Fin out.length) (pos : 0<l) (P : H.SimplePath l x y) :
      PathContactBounds m (bfgExteriorRules n m) actual l x y := by
    let Q : G.SimplePath l (f x) (f y) :=
      ⟨f ∘ P.vertex,hf.comp P.injective,congrArg f P.first,congrArg f P.last,P.consecutive⟩
    have outside (i j) : Q.vertex i≠cycle j := fresh _ (inList_mem out (P.vertex i)) j
    refine ⟨G.exterior_path_contacts_bound cycle (by omega) inj rim longest Q pos (by
      have h := VertexSubset.order_le (⟨l+1,P.vertex,P.injective⟩ : VertexSubset out.length)
      change l+1 ≤ out.length at h
      omega) outside (positive x) (positive y),?_⟩
    intro rule mem eq
    obtain ⟨lenOK,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp numeric rule mem)
    have short : rule.1≤8 := of_decide_eq_true lenOK
    subst l
    exact ⟨contact_rule_sound cycle mLarge inj rim longest h.restrictions.noCycle
      rule short test Q outside,
      contact_rule_sound cycle mLarge inj rim longest h.restrictions.noCycle
        rule short test Q.reverse (fun i j => outside i.rev j)⟩
  let verts := (List.finRange m).map cycle
  have edgeCap : G.edgeCountIn verts≤densityBound m := by
    have b := h.induced_bound cycle inj mLarge small
    rw [← (G.induced cycle).edgeCountIn_finRange,G.edgeCountIn_induced] at b
    exact b
  have count : H.edgeCount=G.edgeCountIn out := edgeCount_induced_list G out
  have cross : (out.map (G.degreeIn verts)).sum = ((List.finRange out.length).map actual).sum := by
    change _ = ((List.finRange out.length).map (G.neighbourCountOn cycle ∘ f)).sum
    rw [← List.map_map,show f=inList out from rfl,map_finRange_inList]
    congr 1
    exact List.map_congr_left fun x _ => G.cycle_degree_eq_contacts cycle x
  have sum := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at sum
  change G.edgeCount = G.edgeCountIn out+G.edgeCountIn verts+(out.map (G.degreeIn verts)).sum at sum
  rw [←count,cross] at sum
  have budget : densityBound n+1-densityBound m≤H.edgeCount+((List.finRange out.length).map actual).sum := by
    have d := h.dense
    omega
  have numerical := bfgExteriorTest_checked n m orders large small
  have cert (r : Nat) (eq : r=n-m) : ∃ options,
      (edgePairs r).Perm options ∧ bfgExteriorCheck m r (bfgDegree n) (bfgRimCap m)
        (densityBound n+1-densityBound m) (bfgExteriorRules n m) options (bfgExteriorPlan n m) = true := by
    subst r
    exact ⟨bfgExteriorOptions n m,bfgExteriorOptions_perm n m,numerical⟩
  obtain ⟨options,covers,verified⟩ := cert out.length size
  have stable := bfgExteriorCheck_sound m (bfgDegree n) (bfgRimCap m)
    (densityBound n+1-densityBound m) (bfgExteriorRules n m) actual degree high paths budget
    options covers (bfgExteriorPlan n m) verified
  intro x y xFresh yFresh edge
  obtain ⟨i,rfl⟩ := exists_inList_of_mem (complete x xFresh)
  obtain ⟨j,rfl⟩ := exists_inList_of_mem (complete y yFresh)
  exact stable i j edge

private def profileCompatible (root : Option (Fin m × Fin m)) (a b : Fin m) : Bool :=
  compatibleRimContacts a b && (root.isNone || (
    !(rimRoute (prescribedRimNeighbours root) b 9 a [a]) &&
    !(rimRoute (prescribedRimNeighbours root) b (m-1) a [a])))

private theorem profileCompatible_sound {G : Graph n} (cycle : Fin m → Fin n) (big : 20≤m)
    (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ ContainsC11 G)
    (root : Option (Fin m×Fin m))
    (chord : ∀ e, root=some e → G.Adj (cycle e.1) (cycle e.2))
    {v : Fin n} (fresh : ∀ i, v≠cycle i) {a b : Fin m}
    (av : G.Adj v (cycle a)) (bv : G.Adj v (cycle b)) : profileCompatible root a b = true := by
  have base := contacts_compatible cycle (by omega) inj rim longest avoid fresh av bv
  have forbidden (d : Nat) (path : rimRoute (prescribedRimNeighbours root) b d a [a] = true) :
      Nonempty (G.SimplePath (d+1) (cycle a) v) := by
    obtain ⟨P,valid⟩ := rimRoute_sound cycle inj (prescribedRimNeighbours root)
      (prescribedRimNeighbours_sound cycle (by omega) rim root chord) path
    let Q := P.snoc v (fun i eq => by
      obtain ⟨t,ht⟩ := valid i
      exact fresh t (eq.symm.trans ht)) (G.symmetric bv)
    exact ⟨Q⟩
  have nine : rimRoute (prescribedRimNeighbours root) b 9 a [a] = false := by
    apply Bool.eq_false_iff.mpr
    intro path
    obtain ⟨Q⟩ := forbidden 9 path
    exact avoid ⟨Q.vertex,Q.injective,G.cycle_embedding_of_closed_path Q av⟩
  have almostFull : rimRoute (prescribedRimNeighbours root) b (m-1) a [a] = false := by
    apply Bool.eq_false_iff.mpr
    intro path
    obtain ⟨Q⟩ := forbidden (m-1) path
    exact longest ⟨m-1+1+1,by omega,Q.vertex,Q.injective,G.cycle_embedding_of_closed_path Q av⟩
  simp [profileCompatible,base,nine,almostFull]

/-- Paths of length ten excluding enough prospective edges at one rim vertex.
The keys are contact masks. Each path stores eleven five-bit labels. -/
private def order31Rim30Paths : Nat → List (Nat × Nat × List Nat)
  | 6 => [
    (168993957, 0, [11584701642934304, 10518175363991584, 12769975177676832, 14001428200785952, 16253228014471200, 18575396572334112, 20897565130197024, 22129018153306144, 24380817966991392, 27934439547963424, 30186239361648672, 32508407919511584, 8173045910964256, 15071381863630880, 23206908915714080, 19795227413940256, 26693563366606880, 25606318165428256, 4686367979145248, 5773637356221344]),
    (173180069, 0, [11584701642934304, 10518175363991584, 12769975177676832, 18575396572334112, 16323596758648864, 20897565130197024, 22129018153306144, 24380817966991392, 26702986524854304, 27934439547963424, 30186239361648672, 32508407919511584, 8173045910964256, 15071381863630880, 13984136662452256, 23206908915714080, 19795227413940256, 29017999667202080, 25606318165428256, 4686367979145248]),
    (173184161, 0, [11584701642934304, 10518175363991584, 12769975177676832, 15092143735539744, 18575396572334112, 16323596758648864, 20897565130197024, 22129018153306144, 24380817966991392, 26702986524854304, 27934439547963424, 30186239361648672, 32508407919511584, 8173045910964256, 17395818164226080, 13984136662452256, 23206908915714080, 19795227413940256, 29017999667202080, 25606318165428256]),
    (278209865, 0, [11585491916916768, 9335891126487072, 13909859498035232, 12822442498164768, 17396410869712928, 20882962241390624, 16308993869842464, 18633361450960928, 23207329822509088, 25531697403627552, 29018248775305248, 24444280403757088, 30255199356553248, 15701273177327648, 26960272245753888, 32589771779967008, 5848587256825888, 2391155189609376, 4642955003294624, 8126207840088992]),
    (303342885, 0, [11584701642934304, 15701273177327648, 17953072991012896, 21330772711540768, 23582572525226016, 29212072059439136, 32589771779967008, 12746945563035680, 8173045910964256, 18558036314523680, 13984136662452256, 24369127066011680, 19795227413940256, 26693563366606880, 25606318165428256, 16233578678388768, 4686367979145248, 22044674971600928, 10497464272357408, 27855771264813088]),
    (307528997, 0, [11584701642934304, 32589771779967008, 17953072991012896, 21330772711540768, 23582572525226016, 25834372338911264, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 13984136662452256, 24369127066011680, 19795227413940256, 26693563366606880, 22119663714535456, 16233578678388768, 4686367979145248, 18558017195673632, 10497464272357408, 27855771264813088]),
    (337987922, 0, [11585491916916768, 10498074917046304, 15072043288594464, 13984626288724000, 18558594660272160, 20882962241390624, 16308993869842464, 23207329822509088, 22119912822638624, 26693881194186784, 27930831775434784, 32504800146982944, 30255199356553248, 13449473363642400, 24708472432068640, 8173026348730400, 17395798601992224, 25531333170268192, 19795218589124640]),
    (345317705, 0, [11585491916916768, 12822442498164768, 17396410869712928, 20882962241390624, 16308993869842464, 18633361450960928, 23207329822509088, 25531697403627552, 29018248775305248, 24444280403757088, 27930831775434784, 32504800146982944, 30255199356553248, 15701273177327648, 26960272245753888, 9335245029607456, 2391155189609376, 4642955003294624, 5874408026403744, 8126207840088992]),
    (346360146, 0, [11585491916916768, 10498074917046304, 15072043288594464, 18633361450960928, 23207329822509088, 20882962241390624, 16308993869842464, 22119912822638624, 26693881194186784, 27930831775434784, 32504800146982944, 29018248775305248, 24444280403757088, 30255199356553248, 13449473363642400, 13909140929873952, 8173026348730400, 17395798601992224, 25531333170268192]),
    (606685778, 0, [13984626288724000, 18558594660272160, 8173707335927840, 12747675707476000, 10498074917046304, 15072043288594464, 27930831775434784, 32504800146982944, 22119912822638624, 26693881194186784, 19795545241520160, 24369513613068320, 20882962241390624, 16308993869842464, 31417383147112480, 11584701642934304, 5848587900651552, 17395798601992224, 25606314709321760]),
    (615058002, 0, [8173707335927840, 12747675707476000, 10498074917046304, 15072043288594464, 29018248775305248, 24444280403757088, 22119912822638624, 26693881194186784, 19795545241520160, 20882962241390624, 16308993869842464, 27930831775434784, 32504800146982944, 31417383147112480, 11584701642934304, 5848587900651552, 17395798601992224, 23206894722189344, 13984122468927520]),
    (623462978, 0, [13984626288724000, 18558594660272160, 8173707335927840, 12747675707476000, 10498074917046304, 15072043288594464, 27930831775434784, 32504800146982944, 30180432565864480, 25606464194316320, 22119912822638624, 26693881194186784, 20882962241390624, 16308993869842464, 19795545241520160, 24369513613068320, 31417383147112480, 11584701642934304, 2361929461200928])]
  | 8 => [
    (139629733, 0, [19720236453668096, 3324319060272384, 6702018780800256, 8953818594485504, 23590517383439616, 25842317197124864, 31471816731337984, 4686391702529280, 20882472857576704, 16308573205505280, 26693563609064704, 22119663956993280, 29017999909659904, 27930754708481280, 13984122060219648, 17470779833001216, 10518000311672064, 12769800125357312, 15091968683220224, 18575221520014592]),
    (173184133, 0, [19720236453668096, 3324319060272384, 8953818594485504, 23590517383439616, 25842317197124864, 29220016917652736, 31471816731337984, 5773636903707904, 4686391702529280, 20882472857576704, 16308573205505280, 26693563609064704, 22119663956993280, 32504654360552704, 27930754708481280, 13984122060219648, 17470779833001216, 10518000311672064, 12769800125357312, 15091968683220224]),
    (346360138, 0, [19720236453668096, 5773606369174784, 8098044817253632, 2361930236110080, 23206894729766144, 13984122476504320, 16308560924583168, 25531333177844992, 29017990849963264, 31342429298042112, 22119657044780288, 27930753164977408, 20882455712364800, 26693552005740800, 10497464271927552, 12821902789277952, 32504648299116800, 18632999082653952, 24444095376029952]),
    (346368322, 0, [19720236453668096, 3450213141652736, 27930839534085376, 32504807905633536, 4687163722900736, 20882970000041216, 16309001628493056, 18633369209611520, 23207337581159680, 22119920581289216, 26693888952837376, 29018256533955840, 24444288162407680, 30255207115203840, 5773606369174784, 25606314716898560, 2361930236110080, 13984122476504320, 31342429298042112])]
  | 0 => [
    (21582165, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136]),
    (22172757, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (22172821, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392]),
    (22303893, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 19806849595443232, 22058649409128480]),
    (22353189, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 31342435967797280]),
    (38966437, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (39081285, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 3524174004745120]),
    (39097509, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (39097637, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456]),
    (42641577, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (43164841, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (43295913, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 19806849595443232, 8173045910964256]),
    (43296041, 0, [15701273177327648, 17953072991012896, 29212072059439136, 26960272245753888, 12746945563035680, 8173045910964256]),
    (71913813, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136]),
    (72635541, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 19806849595443232, 22058649409128480]),
    (72651925, 0, [10518175363991584, 12769975177676832, 15092143735539744, 19806849595443232, 22058649409128480, 24380817966991392]),
    (72652053, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (72697161, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584]),
    (76879185, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (76883273, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (84496725, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136]),
    (85218453, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 19806849595443232, 22058649409128480]),
    (85271877, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 10497464820691872]),
    (88364181, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 19806849595443232, 22058649409128480]),
    (88426833, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 3524148719857600]),
    (88625493, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136]),
    (88674645, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136]),
    (88686933, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136]),
    (88688977, 0, [10498074917046304, 15072043288594464, 19795545241520160, 24369513613068320, 13449473363642400, 22456672618383392]),
    (88690773, 0, [19795545241520160, 24369513613068320, 17470780141045792, 26693552394307616, 15146341306927136, 29017990523455520]),
    (88690965, 0, [22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136, 29017990523455520, 19795565263844256]),
    (88691013, 0, [19795545241520160, 24369513613068320, 22456672618383392, 15146341306927136, 29017990523455520, 17470780164928416]),
    (88691025, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 12821902789267392]),
    (88691029, 0, [19795545241520160, 24369513613068320, 22456672618383392, 17470780141045792, 26693552394307616, 15146341306927136]),
    (89150613, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392]),
    (89396373, 0, [10518175363991584, 12769975177676832, 15092143735539744, 19806849595443232, 22058649409128480, 24380817966991392]),
    (89408661, 0, [10518175363991584, 12769975177676832, 15162512479717408, 17414312293402656, 19806849595443232, 22058649409128480]),
    (89411733, 0, [12840343921854496, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392, 19806849595443232]),
    (89412741, 0, [15162512479717408, 17414312293402656, 10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392]),
    (89412753, 0, [15162512479717408, 17414312293402656, 10518175363991584, 12769975177676832, 29095523826894880, 31347323640580128]),
    (89412757, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 19806849595443232, 22058649409128480]),
    (139547925, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 22044674989355936]),
    (139613333, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392]),
    (139629717, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (139629733, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (143304873, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (143828137, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (152130837, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 22044674989355936]),
    (152196245, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392]),
    (155276565, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 22044674989355936]),
    (155341973, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 24451186711169056, 26702986524854304]),
    (155799829, 0, [31463871873124384, 22456672618383392, 26768533933361184, 17470780141045792, 24444095376066592, 15146341306927136]),
    (155865237, 0, [12840343921854496, 15092143735539744, 17414312293402656, 24451186711169056, 26702986524854304, 29025155082717216]),
    (156259477, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392]),
    (156259605, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 22044674989355936]),
    (156308757, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 15071359443792800]),
    (156308773, 0, [31463871873124384, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080]),
    (156321045, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 22044674989355936]),
    (156324117, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 22044674989355936]),
    (156324885, 0, [26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 22044674989355936, 5848587257639840]),
    (156325125, 0, [31463871873124384, 24444095376066592, 8098043898229664, 10497464288015264, 22044674989355936, 15071359443792800]),
    (156325137, 0, [31463871873124384, 26768533933361184, 10497464288015264, 22044674989355936, 15071359443792800, 3524148742452128]),
    (156325141, 0, [31463871873124384, 26768533933361184, 24444095376066592, 8098043898229664, 10422482413417376, 15071359443792800]),
    (156374165, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (156374181, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (156386453, 0, [10518175363991584, 12769975177676832, 15162512479717408, 17414312293402656, 22129018153306144, 24380817966991392]),
    (156389525, 0, [12840343921854496, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392, 26702986524854304]),
    (156390421, 0, [26768533933361184, 15146341692966944, 24369113946228768, 12821902789642272, 17471197682725792, 22045166054273952]),
    (156390533, 0, [15162512479717408, 17414312293402656, 10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392]),
    (156390545, 0, [15162512479717408, 17414312293402656, 10518175363991584, 12769975177676832, 24451186711169056, 26702986524854304]),
    (156390549, 0, [10518175363991584, 12769975177676832, 15092143735539744, 17414312293402656, 22129018153306144, 24380817966991392]),
    (168470697, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (168989861, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 8173045910964256]),
    (168993957, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (168993961, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (172135589, 0, [10518175363991584, 12769975177676832, 15092143735539744, 24451186711169056, 26702986524854304, 8173045910964256]),
    (172656809, 0, [24451186711169056, 26702986524854304, 22119663714535456, 29017999667202080, 19795218347952160, 31342429049292832]),
    (172658853, 0, [12840343921854496, 15092143735539744, 24451186711169056, 26702986524854304, 10497482211559456, 17395818164226080]),
    (173053093, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (173053221, 0, [17953072991012896, 31463871873124384, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880]),
    (173151397, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (173167749, 0, [15162512479717408, 17414312293402656, 10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392]),
    (173180069, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 26702986524854304, 8173045910964256]),
    (173180073, 0, [10518175363991584, 12769975177676832, 24451186711169056, 26702986524854304, 22129018153306144, 8173045910964256]),
    (173183141, 0, [12840343921854496, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304, 10497482211559456]),
    (173184037, 0, [8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 19795227413940256, 26693563366606880]),
    (173184133, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (173184161, 0, [10518175363991584, 12769975177676832, 15092143735539744, 24451186711169056, 26702986524854304, 22129018153306144]),
    (173184165, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 26702986524854304]),
    (176333993, 0, [10518175363991584, 12769975177676832, 8173045910964256, 15071381863630880, 5848587256825888, 17395797958166560]),
    (176335017, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (176728233, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (176728361, 0, [15701273177327648, 13449473363642400, 17953072991012896, 31463871873124384, 29212072059439136, 26960272245753888]),
    (176826537, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 19795218341324736]),
    (176851113, 0, [17395797936316352, 3524148719857600, 22044674971021248, 26693552005726144, 8173025754562496, 19795218341324736]),
    (176857257, 0, [17395797936316352, 5848587237210048, 24369113488373696, 26693552005726144, 8173025754562496, 22119656858677184]),
    (176859177, 0, [5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144, 8173025754562496]),
    (176859273, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (176859297, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (176859305, 0, [17395797936316352, 5848587237210048, 24369113488373696, 3524148719857600, 22044674971021248, 26693552005726144]),
    (177251497, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (177251625, 0, [15701273177327648, 17953072991012896, 31463871873124384, 26960272245753888, 29212072059439136, 12746945563035680]),
    (177349801, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (177374377, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (177378465, 0, [10518175363991584, 12769975177676832, 15092143735539744, 22129018153306144, 24380817966991392, 8173045910964256]),
    (177381545, 0, [22129018153306144, 24380817966991392, 19795227413940256, 26693563366606880, 17470779832764448, 29017990534105120]),
    (177382441, 0, [8173045910964256, 15071381863630880, 19795227413940256, 26693563366606880, 5848587256825888, 17395797958166560]),
    (177382537, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 5848587256825888, 17395797958166560]),
    (177382561, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (177382569, 0, [10518175363991584, 12769975177676832, 22129018153306144, 24380817966991392, 8173045910964256, 15071381863630880]),
    (273830997, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (273978645, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (273978661, 0, [17953072991012896, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 19795227413940256]),
    (274011429, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 19795227413940256]),
    (274023753, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 19795218347952160]),
    (278177065, 0, [15701273177327648, 17953072991012896, 26960272245753888, 12746945563035680, 8173045910964256, 19795227413940256]),
    (278205777, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (278209833, 0, [15701273177327648, 26960272245753888, 12746945563035680, 8173045910964256, 29092972616321056, 19795227413940256]),
    (278209865, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (286413909, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (286594341, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 19795227413940256]),
    (286598437, 0, [15701273177327648, 12746945563035680, 8173045910964256, 19795227413940256, 26693563366606880, 29092972616321056]),
    (286598469, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 5848587237210048]),
    (289559637, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (289740069, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 29092972616321056]),
    (289753425, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 5848587237815200]),
    (290526501, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 19795227413940256]),
    (290591829, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (290604117, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (290607189, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (290608149, 0, [15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656, 17471197682725792, 22045166054273952]),
    (290608197, 0, [17471177660401696, 22045146031949856, 12821902789642272, 26693552006170656, 20220835745624992, 10497464271914944]),
    (290608209, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 20220835745624992, 12821902789669792]),
    (290608213, 0, [17471177660401696, 22045146031949856, 15146341692966944, 24369113946228768, 12821902789642272, 26693552006170656]),
    (290723109, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 19795227413940256]),
    (290784549, 0, [12746945563035680, 8173045910964256, 15071381863630880, 29092972616321056, 19795227413940256, 26693563366606880]),
    (290787621, 0, [12746945563035680, 10497482211559456, 17395818164226080, 29092972616321056, 19795227413940256, 26693563366606880]),
    (290788389, 0, [8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 29092972616321056, 19795227413940256]),
    (290788641, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 22119663714535456]),
    (290788645, 0, [12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 31342435967797280]),
    (303322437, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 12746946258006944]),
    (303338789, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456]),
    (303342885, 0, [17953072991012896, 15701273177327648, 29212072059439136, 12746945563035680, 8173045910964256, 19795227413940256]),
    (303342889, 0, [15701273177327648, 17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 19795227413940256]),
    (306468165, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 12821919207125920]),
    (306484517, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456]),
    (307254597, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 12821919207125920]),
    (307270949, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456]),
    (307385413, 0, [17471177660401696, 22045146031949856, 26768647984875552, 31342616356423712, 12821902789642272, 20220835745624992]),
    (307401765, 0, [8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 19795227413940256, 26693563366606880]),
    (307500325, 0, [29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080]),
    (307500357, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 12746946258006944]),
    (307512645, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 12821919207125920]),
    (307512649, 0, [26768647984875552, 31342616356423712, 29212072059439136, 10497464287201312, 22044674988541984, 15071359442978848]),
    (307515717, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 12821919207125920]),
    (307516485, 0, [26768647984875552, 31342616356423712, 22119656858781728, 5773637356221344, 12821919207125920, 19720255159792544]),
    (307516677, 0, [29212072059439136, 22119656858781728, 5773637356221344, 12821919207125920, 19720255159792544, 8173046605935520]),
    (307516737, 0, [26768647984875552, 31342616356423712, 29212072059439136, 12821919207125920, 19720255159792544, 5848610305340320]),
    (307516741, 0, [26768647984875552, 31342616356423712, 29212072059439136, 22119656858781728, 5773637356221344, 12821919207125920]),
    (307528997, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 19795227413940256]),
    (307529001, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 19795227413940256]),
    (307532069, 0, [17953072991012896, 29212072059439136, 12746945563035680, 10497482211559456, 19795227413940256, 26693563366606880]),
    (307532837, 0, [8173045910964256, 15071381863630880, 10497482211559456, 17395818164226080, 19795227413940256, 26693563366606880]),
    (307533061, 0, [17953072991012896, 29212072059439136, 24369113488885792, 10497464272357408, 22119656858781728, 5773637356221344]),
    (307533089, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456]),
    (307533093, 0, [17953072991012896, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880, 10497482211559456]),
    (310682921, 0, [15701273177327648, 17953072991012896, 29212072059439136, 26960272245753888, 12746945563035680, 8173045910964256]),
    (310683945, 0, [15701273177327648, 13449473363642400, 17953072991012896, 29212072059439136, 26960272245753888, 24369127066011680]),
    (311469353, 0, [15701273177327648, 17953072991012896, 26960272245753888, 29212072059439136, 12746945563035680, 8173045910964256]),
    (311600169, 0, [8173045910964256, 15071381863630880, 29092972616321056, 19795227413940256, 26693563366606880, 5848587256825888]),
    (311698729, 0, [15701273177327648, 29212072059439136, 26960272245753888, 12746945563035680, 8173045910964256, 19795227413940256]),
    (311698761, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 26768647984875552, 31342616356423712]),
    (311723305, 0, [17953072991012896, 29212072059439136, 26960272245753888, 12746945563035680, 8173045910964256, 15071381863630880]),
    (311727393, 0, [17953072991012896, 26960272245753888, 29212072059439136, 12746945563035680, 8173045910964256, 15071381863630880]),
    (311730473, 0, [15701273177327648, 17953072991012896, 29212072059439136, 26960272245753888, 12746945563035680, 19795227413940256]),
    (311731241, 0, [8173045910964256, 15071381863630880, 29092972616321056, 19795227413940256, 26693563366606880, 17470791113345056]),
    (311731465, 0, [15701273177327648, 17953072991012896, 26960272245753888, 29212072059439136, 5848587256825888, 10448376397951904]),
    (311731489, 0, [15701273177327648, 17953072991012896, 26960272245753888, 29212072059439136, 12746945563035680, 8173045910964256]),
    (311731497, 0, [15701273177327648, 17953072991012896, 29212072059439136, 26960272245753888, 12746945563035680, 8173045910964256]),
    (336893205, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (336930117, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 10497464820691872]),
    (336930121, 0, [12822442498164768, 17396410869712928, 15701273177327648, 5848587256825888, 24444095378327584, 29017990534105120]),
    (336938313, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584]),
    (340038933, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (340084041, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584]),
    (340085065, 0, [10498074917046304, 15072043288594464, 13449473363642400, 22044674988541984, 24444095378327584, 19795218347952160]),
    (340085073, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 5848587237815200]),
    (340825365, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (340870473, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584]),
    (341067081, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584]),
    (341083413, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (341086485, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (341087253, 0, [22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 17969035931939744, 26693552005726144]),
    (341087493, 0, [17953072991012896, 24369113488885792, 10497464272357408, 22044675522032544, 12821903268770720, 26693552005726144]),
    (341087505, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488913312, 10497464272384928, 26693552005726144]),
    (341087509, 0, [17953072991012896, 22044675498149920, 12821903244888096, 24369113488885792, 10497464272357408, 26693552005726144]),
    (341116233, 0, [15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584, 19795218347952160, 31342429049292832]),
    (341131593, 0, [10497464287201312, 22044674988541984, 15071359442978848, 24444095378327584, 19795218347952160, 31342429049292832]),
    (341132361, 0, [10497464287201312, 22044674988541984, 5848587256825888, 17395797958166560, 24444095378327584, 19795218347952160]),
    (341132553, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584]),
    (341132617, 0, [10497464287201312, 22044674988541984, 15071359442978848, 5848587256825888, 17395797958166560, 24444095378327584]),
    (344266065, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (344270153, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (344271177, 0, [12822442498164768, 17396410869712928, 10498074917046304, 15072043288594464, 29018248775305248, 24444280403757088]),
    (345052497, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (345056585, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (345249105, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (345253193, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (345281809, 0, [17953072991012896, 26960272245753888, 22044675498149920, 12821903244888096, 31342429290465312, 10448376397951904]),
    (345285897, 0, [15701273177327648, 17953072991012896, 26960272245753888, 5848587256825888, 29017990534105120, 24444095378327584]),
    (345310537, 0, [29018248775305248, 24444280403757088, 26960272245753888, 15071359442978848, 5848587256825888, 17395797958166560]),
    (345310545, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (345313617, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (345314385, 0, [29018248775305248, 24444280403757088, 31342429290465312, 22119657037203488, 10518745142129568, 12770544955814816]),
    (345314577, 0, [26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904, 8196576584266656, 12770544955814816]),
    (345314625, 0, [29018248775305248, 24444280403757088, 26960272245753888, 10448376397951904, 8196576584266656, 12770544955814816]),
    (345314641, 0, [29018248775305248, 24444280403757088, 26960272245753888, 31342429290465312, 22119657037203488, 10448376397951904]),
    (345317705, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (345318473, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 5848587256825888, 26768533893515296]),
    (345318665, 0, [15701273177327648, 26960272245753888, 5848587256825888, 17395797958166560, 24444095378327584, 29017990534105120]),
    (345318721, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (345318729, 0, [12822442498164768, 17396410869712928, 29018248775305248, 24444280403757088, 15701273177327648, 26960272245753888]),
    (352658757, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 10497464820691872]),
    (352667985, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 5848587237815200]),
    (353445189, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 10497464820691872]),
    (353641797, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 10497464820691872]),
    (353706309, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 10497464820691872]),
    (353707077, 0, [12822442498164768, 17396410869712928, 8173025755072544, 22044674971600928, 10497464820691872, 19720237073953696]),
    (353707269, 0, [15701273177327648, 8173025755072544, 22044674971600928, 12822462520488864, 17396430892037024, 10497464820691872]),
    (353707329, 0, [12822442498164768, 17396410869712928, 15701273177327648, 10497464820691872, 19720237073953696, 8173025755100064]),
    (353707333, 0, [12822442498164768, 17396410869712928, 15701273177327648, 8173025755072544, 22044674971600928, 10497464820691872]),
    (356600145, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 5848587237815200]),
    (356796753, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 5848587237815200]),
    (356845905, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 5848587237815200]),
    (356862033, 0, [10498074917046304, 15072043288594464, 8173026348730400, 17395798601992224, 13465436304569248, 5848587237815200]),
    (356862225, 0, [13449473363642400, 8173026348730400, 17395798601992224, 10498094939370400, 15072063310918560, 5848587237815200]),
    (356862273, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026372613024, 17395798625874848, 5848587237815200]),
    (356862289, 0, [10498074917046304, 15072043288594464, 13449473363642400, 8173026348730400, 17395798601992224, 5848587237815200])]
  | _ => []

private def decodeSite (m i : Nat) : Option (Fin m) :=
  if h : i<m then some ⟨i,h⟩ else none

private def witnessRoute (neighbours : Option (Fin m) → List (Option (Fin m)))
    (a b : Fin m) (word : Nat) : Bool :=
  let sites := (List.range 11).map fun k => decodeSite m ((word >>> (5*k)) % 32)
  let links := sites.zip sites.tail
  let next := fun i => ((links.filter fun link => link.1 == i).map Prod.snd).filter
    (neighbours i).contains
  decodeSite m ((word >>> 50) % 32) == some b &&
    rimRoute next (some b) 10 (some a) [some a]

private theorem witnessRoute_sound {G : Graph n} (labels : Option (Fin m) → Fin n)
    (injective : Function.Injective labels) (neighbours : Option (Fin m) → List (Option (Fin m)))
    (sound : ∀ i j, j ∈ neighbours i → G.Adj (labels i) (labels j))
    {a b : Fin m} {word : Nat} (ok : witnessRoute neighbours a b word = true) :
    Nonempty (G.SimplePath 10 (labels (some a)) (labels (some b))) := by
  obtain ⟨_,route⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨P,_⟩ := rimRoute_sound labels injective _ (fun i j mem =>
    sound i j (List.contains_iff_mem.mp (List.mem_filter.mp mem).2)) route
  exact ⟨P⟩

private def chosenProfilePaths (root : Option (Fin m × Fin m)) (contacts : List (Fin m)) :
    Option (Fin m × List Nat) :=
  let mask := (contacts.map fun i => 1 <<< i.val).sum
  let key := root.elim 0 (fun e => e.2.val)
  ((order31Rim30Paths key).find? fun entry => entry.1 == mask).bind fun entry =>
    (decodeSite m entry.2.1).map fun v => (v,entry.2.2)

private def closesProfileCycle (root : Option (Fin m × Fin m)) (contacts : List (Fin m))
    (words : Option (List Nat)) (a b : Fin m) : Bool :=
  let neighbours := outsideRimNeighbours root contacts
  match words with
  | none => rimRoute neighbours (some b) 10 (some a) [some a]
  | some paths => paths.any (witnessRoute neighbours a b)

private theorem closesProfileCycle_sound {G : Graph n} (cycle : Fin m → Fin n)
    (large : 2≤m) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (root : Option (Fin m×Fin m)) (chord : ∀ e, root=some e → G.Adj (cycle e.1) (cycle e.2))
    (contacts : List (Fin m)) (v : Fin n) (fresh : ∀ i, v≠cycle i)
    (joins : ∀ i∈contacts, G.Adj v (cycle i))
    (words : Option (List Nat)) {a b : Fin m}
    (tested : closesProfileCycle root contacts words a b = true)
    (edge : G.Adj (cycle a) (cycle b)) : ContainsC11 G := by
  let labels := fun x : Option (Fin m) => x.elim v cycle
  let neighbours := outsideRimNeighbours root contacts
  have inj' : Function.Injective labels := outside_rim_labels_injective inj fresh
  have sound := outsideRimNeighbours_sound cycle large rim root chord contacts v joins
  obtain ⟨P⟩ : Nonempty (G.SimplePath 10 (cycle a) (cycle b)) := by
    cases words with
    | none =>
      obtain ⟨P,_⟩ := rimRoute_sound labels inj' neighbours sound tested
      exact ⟨P⟩
    | some paths =>
      obtain ⟨word,_,ok⟩ := List.any_eq_true.mp tested
      exact witnessRoute_sound labels inj' neighbours sound ok
  exact ⟨P.vertex,P.injective,G.cycle_embedding_of_closed_path P (G.symmetric edge)⟩

private def profileAdjacent (bipartite : Bool) (root : Option (Fin m × Fin m))
    (contacts : List (Fin m)) (words : Option (List Nat)) (a b : Fin m) : Bool :=
  (a != b) && (!bipartite || a.val%2 != b.val%2) &&
    !(closesProfileCycle root contacts words a b)

private def profileDegreeTest (n d : Nat) (bipartite : Bool) (root : Option (Fin m × Fin m))
    (contacts : List (Fin m)) (words : Option (List Nat)) (i : Fin m) : Bool :=
  decide ((List.finRange m).countP (profileAdjacent bipartite root contacts words i) +
    (n-m-1) + (if contacts.contains i then 1 else 0) < d)

private def profileDegreeFailure (n d : Nat) (bipartite : Bool) (root : Option (Fin m × Fin m))
    (contacts : List (Fin m)) : Bool :=
  if n=31 ∧ m=30 then
    (chosenProfilePaths root contacts).any (fun (i,words) =>
      profileDegreeTest n d bipartite root contacts (some words) i)
  else (List.finRange m).any (profileDegreeTest n d bipartite root contacts none)

private theorem profileDegreeFailure_has_vertex (n d : Nat) (bipartite : Bool)
    (root : Option (Fin m × Fin m)) (contacts : List (Fin m))
    (ok : profileDegreeFailure n d bipartite root contacts=true) :
    ∃ (i : Fin m) (words : Option (List Nat)),
      (List.finRange m).countP (profileAdjacent bipartite root contacts words i) +
      (n-m-1) + (if contacts.contains i then 1 else 0) < d := by
  unfold profileDegreeFailure at ok
  split at ok
  · cases h : chosenProfilePaths root contacts with
    | none => simp [h] at ok
    | some q =>
      obtain ⟨i,words⟩ := q
      have check : profileDegreeTest n d bipartite root contacts (some words) i=true := by
        simpa only [h,Option.any_some] using ok
      exact ⟨i,some words,of_decide_eq_true check⟩
  · obtain ⟨i,_,hit⟩ := List.any_eq_true.mp ok
    exact ⟨i,none,of_decide_eq_true hit⟩

private def mixedContacts (A : List (Fin m)) : Bool :=
  (A.any fun i => i.val%2==0) && (A.any fun i => i.val%2==1)

private def oneExteriorCheck (n d : Nat) (bipartite : Bool)
    (root : Option (Fin m×Fin m)) (seed : Option (Fin m)) : Bool :=
  let available := match seed with
    | none => List.finRange m
    | some q => ((List.finRange m).erase q).filter (profileCompatible root q)
  rimSelectionsCheck (profileCompatible root)
    (fun A => (bipartite && !mixedContacts A) || profileDegreeFailure n d bipartite root A)
    d m seed.toList available

private theorem oneExteriorCheck_sound {G : Graph n} (cycle : Fin m → Fin n) (big : 20≤m)
    (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsC11 G)
    (bipartite : Bool) (parity : bipartite=true → ∀ i j, G.Adj (cycle i) (cycle j) →
      i.val%2≠j.val%2)
    (root : Option (Fin m×Fin m)) (chord : ∀ e, root=some e → G.Adj (cycle e.1) (cycle e.2))
    (seed : Option (Fin m)) {v : Fin n} (fresh : ∀ i, v≠cycle i)
    (seeded : ∀ s∈seed.toList, G.Adj v (cycle s))
    (mixed : bipartite=true → ∃ i j, i.val%2=0 ∧ j.val%2=1 ∧ G.Adj v (cycle i) ∧ G.Adj v (cycle j))
    (d : Nat) (minimum : ∀ x, d≤G.degreeIn (List.finRange n) x)
    (large : d≤G.neighbourCountOn cycle v)
    {ambient : Nat} (fitsOrder : n ≤ ambient)
    (check : oneExteriorCheck ambient d bipartite root seed=true) : False := by
  classical
  let fits := G.neighbourProfile cycle v
  let possible := match seed with
    | none => List.finRange m
    | some q => ((List.finRange m).erase q).filter (profileCompatible root q)
  let A := seed.toList ++ possible.filter fits
  have compatible (i j : Fin m) (hi : fits i=true) (hj : fits j=true) :=
    profileCompatible_sound cycle big inj rim longest avoid root chord fresh
      (of_decide_eq_true hi) (of_decide_eq_true hj)
  have real (i : Fin m) : i∈A ↔ G.Adj v (cycle i) := by
    cases seed with
    | none => simp [A,possible,fits,Graph.neighbourProfile]
    | some q =>
      have present : fits q=true := decide_eq_true (seeded q (by simp))
      change i ∈ [q] ++ (((List.finRange m).erase q).filter (profileCompatible root q)).filter fits ↔ _
      constructor
      · intro hi
        rcases List.mem_append.mp hi with initial | later
        · have eq : i=q := List.mem_singleton.mp initial
          exact eq ▸ seeded q (by simp)
        · exact of_decide_eq_true (List.mem_filter.mp later).2
      · intro hi
        by_cases eq : i=q
        · simp [eq]
        · have allowed : i ∈ (List.finRange m).erase q :=
            (List.nodup_finRange m).mem_erase_iff.mpr ⟨eq,List.mem_finRange _⟩
          exact List.mem_append_right _ (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨allowed,compatible _ _ present (decide_eq_true hi)⟩,decide_eq_true hi⟩)
  have distinct : A.Nodup := by
    cases seed with
    | none => exact (List.nodup_finRange m).filter _
    | some q =>
      apply List.nodup_cons.mpr
      exact ⟨fun hit => (List.nodup_finRange m).not_mem_erase
        (List.mem_filter.mp (List.mem_filter.mp hit).1).1,
        (((List.nodup_finRange m).erase _).filter _).filter _⟩
  have profileSize : A.length=G.neighbourCountOn cycle v := by
    rw [Graph.neighbourCountOn_eq_countP,List.countP_eq_length_filter]
    exact (List.perm_ext_iff_of_nodup distinct ((List.nodup_finRange m).filter _)).mpr
      (fun i => by rw [real]; simp [Graph.neighbourProfile]) |>.length_eq
  have result := rimSelectionsCheck_sound (profileCompatible root)
    (fun A => (bipartite && !mixedContacts A) || profileDegreeFailure ambient d bipartite root A)
    d fits compatible m seed.toList possible (by change d≤A.length; omega) check
  have fail : profileDegreeFailure ambient d bipartite root A=true := by
    rcases Bool.or_eq_true_iff.mp result with miss | fail
    · obtain ⟨hB,notMixed⟩ := Bool.and_eq_true_iff.mp miss
      obtain ⟨i,j,even,odd,vi,vj⟩ := mixed hB
      have positive : mixedContacts A=true := Bool.and_eq_true_iff.mpr
        ⟨List.any_eq_true.mpr ⟨i,(real i).mpr vi,by simp [even]⟩,
         List.any_eq_true.mpr ⟨j,(real j).mpr vj,by simp [odd]⟩⟩
      change (!mixedContacts A) = true at notMixed
      simp [positive] at notMixed
    · exact fail
  obtain ⟨i,words,deficient⟩ := profileDegreeFailure_has_vertex ambient d bipartite root A fail
  have preserves (j : Fin m) (adj : G.Adj (cycle i) (cycle j)) :
      profileAdjacent bipartite root A words i j = true := by
    have ne : i≠j := fun eq => G.loopless _ (eq ▸ adj)
    have both : (!bipartite || i.val%2 != j.val%2) = true := by
      cases h : bipartite
      · simp
      · simpa using parity h i j adj
    have route : closesProfileCycle root A words i j=false := by
      apply Bool.eq_false_iff.mpr
      intro check
      apply avoid
      exact closesProfileCycle_sound cycle (by omega) inj rim root chord A v fresh
        (fun k hk => (real k).mp hk) words check adj
    unfold profileAdjacent
    rw [both,route]
    simp [ne]
  have contactsCap : G.neighbourCountOn cycle (cycle i) ≤
      (List.finRange m).countP (profileAdjacent bipartite root A words i) := by
    rw [Graph.neighbourCountOn_eq_countP]
    simp only [List.countP_eq_length_filter]
    have nd : ((List.finRange m).filter (G.neighbourProfile cycle (cycle i))).Nodup :=
      (List.nodup_finRange m).filter _
    apply nd.length_le_of_subset
    intro j hj
    exact List.mem_filter.mpr ⟨List.mem_finRange _,preserves j
      (of_decide_eq_true (List.mem_filter.mp hj).2)⟩
  obtain ⟨out,nd,_,complete,perm,size⟩ := Graph.partition_around cycle inj
  have inOut : v∈out := complete v fresh
  have toOut : G.degreeIn out (cycle i) ≤ n-m-1+(if A.contains i then 1 else 0) := by
    have split := (List.perm_cons_erase inOut).countP_eq (fun v => decide (G.Adj (cycle i) v))
    change G.degreeIn out (cycle i) = G.degreeIn (v::out.erase v) (cycle i) at split
    rw [show v::out.erase v=[v]++out.erase v from rfl,G.degreeIn_append] at split
    have single : G.degreeIn [v] (cycle i) = if A.contains i then 1 else 0 := by
      by_cases e : G.Adj v (cycle i)
      · simp [Graph.degreeIn,G.symmetric e,(real i).mpr e]
      · have no : ¬G.Adj (cycle i) v := fun bad => e (G.symmetric bad)
        simp [Graph.degreeIn,no,show i ∉ A from fun h => e ((real i).mp h)]
    have rest : G.degreeIn (out.erase v) (cycle i)≤(out.erase v).length := List.countP_le_length
    rw [List.length_erase_of_mem inOut] at rest
    omega
  have exactDegree : G.degreeIn (List.finRange n) (cycle i) =
      G.degreeIn out (cycle i)+G.neighbourCountOn cycle (cycle i) := by
    rw [← G.cycle_degree_eq_contacts,← G.degreeIn_append]
    exact perm.countP_eq _
  have high := minimum (cycle i)
  omega

private theorem bfg_contacts_after_stable_exterior {G : Graph n} (cycle : Fin m → Fin n)
    (inj : Function.Injective cycle) (minimum : ∀ v, d ≤ G.degreeIn (List.finRange n) v)
    (stable : ∀ x y, (∀ i, x≠cycle i) → (∀ i, y≠cycle i) → ¬ G.Adj x y)
    {v : Fin n} (fresh : ∀ i, v≠cycle i) : d≤G.neighbourCountOn cycle v := by
  obtain ⟨out,_,outside,_,perm,_⟩ := Graph.partition_around cycle inj
  have eq : G.degreeIn (List.finRange n) v =
      G.degreeIn out v+G.neighbourCountOn cycle v := by
    rw [←G.cycle_degree_eq_contacts,←G.degreeIn_append]
    exact perm.countP_eq _
  rw [degreeIn_eq_zero (fun w hw => stable v w fresh (outside w hw)),Nat.zero_add] at eq
  exact eq ▸ minimum v

private theorem bfg_cycle_rotation {G : Graph n} (cycle : Fin m → Fin n) (start : Fin m)
    (inj : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) :
    Function.Injective (fun i : Fin m => cycle (cycleStep start i.val)) ∧
      ∀ i : Fin m, G.Adj (cycle (cycleStep start i.val))
        (cycle (cycleStep start (cycleStep i 1).val)) := by
  refine ⟨inj.comp (cycleRotation_injective start),fun i => ?_⟩
  have eq : cycleStep start (cycleStep i 1).val = cycleStep (cycleStep start i.val) 1 := by
    apply Fin.ext
    change (start.val + (i.val + 1) % m) % m = ((start.val + i.val) % m + 1) % m
    rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  rw [eq]
  exact rim _

def bfgNonspanningCheck (n m : Nat) : Bool :=
  if positive : 20≤m then
    let zero : Fin m := ⟨0,by omega⟩
    let d := bfgDegree n
    let ambient := if n=31 then 31 else 28
    if bfgRimCap m<d then true
    else if m%2=1 then oneExteriorCheck ambient d false none (some zero)
    else (List.finRange m).all (fun j =>
        if 2≤j.val ∧ j.val≤m/2 ∧ j.val%2=0 ∧ j.val≠10 then
          oneExteriorCheck ambient d false (some (zero,j)) none
        else true) && oneExteriorCheck ambient d true none (some zero)
  else false

theorem bfg_nonspanning_contradiction {G : Graph n} (h : MinimalDensityCounterexample G)
    (orders : degreeThresholdOrder n) (cycle : Fin m → Fin n)
    (large : 2*bfgDegree n≤m) (small : m<n)
    (inj : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m+1))
    (certificate : bfgNonspanningCheck n m = true) : False := by
  classical
  have order : n≤31 := by unfold degreeThresholdOrder at orders; omega
  have dLower : 10≤bfgDegree n := by unfold bfgDegree; split <;> omega
  have mLarge : 20≤m := by omega
  have room : n-m ≤ bfgDegree n := by unfold bfgDegree at large ⊢; split at large <;> split <;> omega
  let zero : Fin m := ⟨0,by omega⟩
  have minimum := bfg_minimum h orders
  have contacts (c : Fin m → Fin n) (i : Function.Injective c)
      (r : ∀ a, G.Adj (c a) (c (cycleStep a 1))) {v : Fin n}
      (f : ∀ a, v≠c a) : bfgDegree n≤G.neighbourCountOn c v :=
    bfg_contacts_after_stable_exterior c i minimum
      (bfg_exterior_independent h orders c large small i r longest) f
  have existsOutside : ∃ v : Fin n, ∀ i, v≠cycle i := by
    obtain ⟨out,_,fresh,_,_,size⟩ := Graph.partition_around cycle inj
    have pos : 0<out.length := by omega
    exact ⟨out[0],fresh _ (List.getElem_mem _)⟩
  by_cases cap : bfgRimCap m<bfgDegree n
  · obtain ⟨v,fresh⟩ := existsOutside
    exact Nat.not_lt_of_ge (Nat.le_trans (contacts cycle inj rim fresh)
      (bfgRimCap_sound cycle mLarge (by omega) inj rim longest h.restrictions.noCycle v fresh)) cap
  have ambient : n ≤ (if n=31 then 31 else 28) := by
    split
    · omega
    · rcases orders with ⟨_,hi⟩ | rfl
      · exact hi
      · contradiction
  have cert := certificate
  unfold bfgNonspanningCheck at cert
  simp only [dite_eq_left mLarge,ite_eq_right cap] at cert
  by_cases odd : m%2=1
  · rw [ite_eq_left odd] at cert
    obtain ⟨v,fresh⟩ := existsOutside
    have high := contacts cycle inj rim fresh
    have touched : ∃ i, G.Adj v (cycle i) := by
      apply Classical.byContradiction
      intro absent
      have z := (G.neighbourCountOn_eq_zero cycle v).mpr (fun i e => absent ⟨i,e⟩)
      omega
    obtain ⟨first,edge⟩ := touched
    let c (i : Fin m) := cycle (cycleStep first i.val)
    obtain ⟨ci,cr⟩ := bfg_cycle_rotation cycle first inj rim
    have vf (i : Fin m) : v≠c i := fresh _
    have cz : c zero=cycle first := congrArg cycle (Fin.ext (Nat.mod_eq_of_lt first.isLt))
    exact oneExteriorCheck_sound c mLarge ci cr longest h.restrictions.noCycle false (by simp)
      none (by simp) (some zero) vf (by simpa [cz]) (by simp)
      _ minimum (contacts c ci cr vf) ambient cert
  rw [ite_eq_right odd] at cert
  obtain ⟨chordChecks,mixCheck⟩ := Bool.and_eq_true_iff.mp cert
  have stable := bfg_exterior_independent h orders cycle large small inj rim longest
  by_cases chord : ∃ i j, i.val%2=j.val%2 ∧ G.Adj (cycle i) (cycle j)
  · let H := G.induced cycle
    have nonbip : ¬ H.Bipartite := by
      intro bip
      obtain ⟨side,across⟩ := bip
      obtain ⟨_,par⟩ := alternating_cycle_colours (by omega) side (fun i => across _ _ (rim i))
      obtain ⟨i,j,same,edge⟩ := chord
      exact across i j edge ((par i j).mpr same)
    obtain ⟨labels,li,lr,j,jlo,jhi,even,adj⟩ :=
      Graph.normalized_hamiltonian_cycle (G:=H) (by omega) (by omega) nonbip id (fun _ _ e => e) rim
    let c := cycle ∘ labels
    have ci := inj.comp li
    have cr : ∀ i, G.Adj (c i) (c (cycleStep i 1)) := lr
    have ed : G.Adj (c zero) (c j) := adj
    have notTen : j.val≠10 := by
      intro ten
      let P := G.path_along_cycle c ci cr zero (l:=10) (by omega)
      apply h.restrictions.noCycle
      have eq : cycleStep zero 10 = j := Fin.ext (by change 10%m = j.val; rw [ten,Nat.mod_eq_of_lt (by omega)])
      exact ⟨P.vertex,P.injective,G.cycle_embedding_of_closed_path P (G.symmetric (eq.symm ▸ ed))⟩
    have check := List.all_eq_true.mp chordChecks j (List.mem_finRange j)
    rw [ite_eq_left ⟨jlo,jhi,even,notTen⟩] at check
    obtain ⟨v,vf⟩ := existsOutside
    have fresh (i : Fin m) : v≠c i := vf _
    exact oneExteriorCheck_sound c mLarge ci cr longest h.restrictions.noCycle false (by simp)
      (some (zero,j)) (by intro p hp; cases Option.some.inj hp; exact ed)
      none fresh (by simp) (by simp) _ minimum (contacts c ci cr fresh) ambient check
  rcases G.even_cycle_parity_obstruction cycle inj h.not_bipartite minimum room with bad | mixed | wrong
  · exact chord bad
  · obtain ⟨v,fresh,i,j,hij,vi,vj⟩ := mixed
    obtain ⟨first,second,firstEven,secondOdd,eFirst,eSecond⟩ :
        ∃ a b : Fin m, a.val%2=0 ∧ b.val%2=1 ∧ G.Adj v (cycle a) ∧ G.Adj v (cycle b) := by
      by_cases e : i.val%2=0
      · exact ⟨i,j,e,by omega,vi,vj⟩
      · exact ⟨j,i,by omega,by omega,vj,vi⟩
    let c (i : Fin m) := cycle (cycleStep first i.val)
    obtain ⟨ci,cr⟩ := bfg_cycle_rotation cycle first inj rim
    have vf (i : Fin m) : v≠c i := fresh _
    have cz : c zero=cycle first := congrArg cycle (Fin.ext (Nat.mod_eq_of_lt first.isLt))
    have even : m%2=0 := by omega
    have rotParity (i : Fin m) : (cycleStep first i.val).val%2=i.val%2 := by
      change ((first.val+i.val)%m)%2=i.val%2
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr even),Nat.add_mod,firstEven]
      simp
    have rotation := spanning_surjective (fun i : Fin m => cycleStep first i.val)
      (cycleRotation_injective first)
    obtain ⟨q,hq⟩ := rotation second
    have qOdd : q.val%2=1 := by rw [←rotParity q,hq,secondOdd]
    have qEdge : G.Adj v (c q) := by change G.Adj v (cycle (cycleStep first q.val)); rwa [hq]
    exact oneExteriorCheck_sound c mLarge ci cr longest h.restrictions.noCycle true
      (fun _ a b e eq => chord ⟨_,_,by rw [rotParity,rotParity]; exact eq,e⟩)
      none (by simp) (some zero) vf (by simpa [cz])
      (fun _ => ⟨zero,q,rfl,qOdd,cz.symm ▸ eFirst,qEdge⟩)
      _ minimum (contacts c ci cr vf) ambient mixCheck
  · obtain ⟨x,y,hx,hy,edge,_⟩ := wrong
    exact stable x y hx hy edge

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass28_20 : bfgNonspanningCheck 28 20 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass28_22 : bfgNonspanningCheck 28 22 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass28_24 : bfgNonspanningCheck 28 24 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass28_25 : bfgNonspanningCheck 28 25 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass28_26 : bfgNonspanningCheck 28 26 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass31_22 : bfgNonspanningCheck 31 22 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass31_24 : bfgNonspanningCheck 31 24 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass31_26 : bfgNonspanningCheck 31 26 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass31_28 : bfgNonspanningCheck 31 28 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass31_29 : bfgNonspanningCheck 31 29 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bfgNonspanningPass31_30 : bfgNonspanningCheck 31 30 = true := by decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private theorem verifyNonspanning28 (m : Nat) (lo : 20≤m) (hi : m<28) :
    bfgNonspanningCheck 28 m = true := by
  rcases (show m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bfgNonspanningPass28_20
  · decide +kernel
  · exact bfgNonspanningPass28_22
  · decide +kernel
  · exact bfgNonspanningPass28_24
  · exact bfgNonspanningPass28_25
  · exact bfgNonspanningPass28_26
  · decide +kernel

private theorem verifyNonspanning31 (m : Nat) (lo : 22≤m) (hi : m<31) :
    bfgNonspanningCheck 31 m = true := by
  rcases (show m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 ∨ m=30 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bfgNonspanningPass31_22
  · decide +kernel
  · exact bfgNonspanningPass31_24
  · decide +kernel
  · exact bfgNonspanningPass31_26
  · decide +kernel
  · exact bfgNonspanningPass31_28
  · exact bfgNonspanningPass31_29
  · exact bfgNonspanningPass31_30

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bfgNonspanningCheck_checked (n m : Nat) (orders : degreeThresholdOrder n)
    (large : 2*bfgDegree n≤m) (small : m<n) : bfgNonspanningCheck n m=true := by
  rcases orders with lower | rfl
  · have neq : n≠31 := by rcases lower with ⟨_,u⟩; omega
    have ncap := lower.2
    have mlo : 20≤m := by simpa [bfgDegree,neq] using large
    have eq : bfgNonspanningCheck n m=bfgNonspanningCheck 28 m := by
      simp [bfgNonspanningCheck,bfgDegree,neq]
    rw [eq]
    exact verifyNonspanning28 m mlo (by omega)
  · have mlo : 22≤m := by simpa [bfgDegree] using large
    exact verifyNonspanning31 m mlo small

/-- The hereditary high-minimum-degree stage at orders 23–28 and 31.
Spanning rims use chord packings. On a nonspanning rim, the edge-loss
inequality and exterior paths first force an independent exterior. -/
theorem MinimalDensityCounterexample.not_degreeThresholdOrder {G : Graph n}
    (h : MinimalDensityCounterexample G) : ¬ degreeThresholdOrder n := by
  intro orders
  have eq : densityMinDegree n=bfgDegree n := by
    rcases orders with ⟨_,hi⟩ | rfl
    · simp [densityMinDegree,bfgDegree,show n≤30 by omega,show n≠31 by omega]
    · decide
  have long : G.HasCycleAtLeast (2*bfgDegree n) := by
    simpa only [eq] using h.circumference_lower h.order_gt_twenty
  let candidate (m : Nat) := 2*bfgDegree n≤m ∧ ∃ cycle : Fin m → Fin n,
    Function.Injective cycle ∧ ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
  obtain ⟨m,⟨large,cycle,inj,rim⟩,maximal⟩ := exists_maximal_nat_of_bound candidate n long
    (by rintro _ ⟨_,f,hf,_⟩; exact VertexSubset.order_le ⟨_,f,hf⟩)
  have upper : m≤n := VertexSubset.order_le ⟨_,cycle,inj⟩
  by_cases equal : m=n
  · subst m
    exact h.not_bipartite
      (bipartite_of_hamiltonian_at_density_threshold orders h.dense h.restrictions.noCycle cycle inj rim)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨k,len,f,fi,fr⟩
    have bound := maximal k (show candidate k from ⟨by omega,f,fi,fr⟩)
    omega
  exact bfg_nonspanning_contradiction h orders cycle large (by omega) inj rim longest
    (bfgNonspanningCheck_checked n m orders large (by omega))

theorem MinimalDensityCounterexample.remaining_order {G : Graph n}
    (h : MinimalDensityCounterexample G) : n=29 ∨ n=30 ∨ (32≤n ∧ n≤41) := by
  have base := h.not_small_order h.order_gt_twenty
  have upper := h.orderUpper
  have out := h.not_degreeThresholdOrder
  unfold degreeThresholdOrder at out
  omega

end RamseyC11
end
