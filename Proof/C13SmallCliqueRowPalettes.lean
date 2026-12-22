module
import all C13ColourSmallCliqueCoreFrontier

/-! Christian Hissibini, private. Each row partitions permitted
positions into classes in which any two contacts shorten the return.
Only the row at threshold nine and length twelve needs a separate
certificate for seven positions. -/
namespace Erdos556External.C13SmallCliqueRowPalettes

open C13SmallCliqueMarkedBlocks (threshold)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def data : Array (Array (Array (Array Nat))) := #[
#[
  #[
    #[0,1,2,0,1,2,3,4,5,3,4,5],
    #[],
    #[0,1,2,0,1,2,0,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,3,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,3,4,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,3,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,3,4,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,3,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,3,4,1,2,4,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,4,5,3,4,5]
  ],
  #[
    #[0,1,2,0,1,3,4,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,3,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,3,4,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,3,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,3,4,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,3,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,3,4,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,5,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,3,1,2,5,3,4,5]
  ],
  #[
    #[0,1,2,0,1,2,0,1,2,3,4,5],
    #[0,1,2,0,1,2,0,3,1,2,3,4,5],
    #[0,1,2,0,1,2,0,3,4,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,3,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,3,4,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,3,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,3,4,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,3,1,2,3,4,5],
    #[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,3,4,1,2,3,4,5]
  ]
],
#[
  #[
    #[1,2,3,1,2,3,4,0,9,9,4,0],
    #[2,3,4,2,3,4,1,0,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,9,9,9,9,9,9,1,0],
    #[3,4,2,3,4,2,1,0,9,9,9,9,9,9,9,9,9,9,9,9,9,1,0]
  ],
  #[
    #[2,3,1,2,3,1,0,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,9,9,9,9,9,9,4,0],
    #[2,3,1,2,3,1,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,0]
  ],
  #[
    #[1,3,0,1,3,0,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,2],
    #[1,3,0,1,3,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,2]
  ]
],
#[
  #[
    #[0,1,9,9,0,1,2,3,9,9,2,3],
    #[0,2,9,9,9,0,2,1,9,9,9,3,1],
    #[0,2,9,9,9,9,0,1,9,9,9,9,3,1],
    #[0,1,9,9,9,9,9,0,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3]
  ],
  #[
    #[0,2,9,9,9,0,1,9,9,9,3,1],
    #[0,1,9,9,9,9,0,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3]
  ],
  #[
    #[0,1,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3],
    #[0,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,3]
  ]
]
]

def quota (mode : Fin 3) : Nat := 6-mode.val

def exceptional (a : Fin 3) (q : Fin 12) (mode : Fin 3) : Prop :=
  a=0 ∧ q=1 ∧ mode=0

def allowed (a : Fin 3) (q : Fin 12) (mode : Fin 3) (i : Fin 23) : Prop :=
  i.val ≤ q.val+11 ∧
    (mode.val ≥ 1→¬(threshold a ≤ i.val+1 ∧ i.val+1 < q.val+11)) ∧
    (mode.val=2→¬(threshold a ≤ q.val+11-i.val+1 ∧ q.val+11-i.val+1 < q.val+11))

instance (a : Fin 3) (q : Fin 12) (mode : Fin 3) : Decidable (exceptional a q mode) := by
  unfold exceptional
  infer_instance

instance (a : Fin 3) (q : Fin 12) (mode : Fin 3) (i : Fin 23) : Decidable (allowed a q mode i) := by
  unfold allowed
  infer_instance

def index (a : Fin 3) (q : Fin 12) (mode : Fin 3) (i : Fin 23) : Nat :=
  ((((data[mode.val]?.getD #[])[a.val]?.getD #[])[q.val]?.getD #[])[i.val]?.getD 9)

private def line (a : Fin 3) (q : Fin 12) (mode : Fin 3) : Array Nat :=
  ((data[mode.val]?.getD #[])[a.val]?.getD #[])[q.val]?.getD #[]

private def groups (xs : Array Nat) (m : Nat) : List (List Nat) :=
  (List.range m).map (fun c=>(List.range xs.size).filter (fun i=>xs[i]?.getD 9 == c))

private def inLane (a : Fin 3) (q : Fin 12) (mode : Fin 3) (i : Nat) : Bool :=
  decide (mode.val ≥ 1→¬(threshold a ≤ i+1 ∧ i+1 < q.val+11)) &&
  decide (mode.val=2→¬(threshold a ≤ q.val+11-i+1 ∧ q.val+11-i+1 < q.val+11))

private def good (a : Fin 3) (q : Fin 12) (i j : Nat) : Bool :=
  decide (i < j→3 ≤ j-i ∧ j-i ≤ q.val+13-threshold a)

private def check (a : Fin 3) (q : Fin 12) (mode : Fin 3) : Bool :=
  let xs := line a q mode
  let m := quota mode
  ((List.range (q.val+12)).all (fun i=>!inLane a q mode i || decide (xs[i]?.getD 9 < m))) &&
    ((groups xs m).all (fun G=>G.all (fun i=>G.all (good a q i))))

private theorem check00 : ∀ q : Fin 12,¬exceptional 0 q 0 → check 0 q 0=true := by
  decide +kernel

private theorem check01 : ∀ q : Fin 12,¬exceptional 0 q 1 → check 0 q 1=true := by
  decide +kernel

private theorem check02 : ∀ q : Fin 12,¬exceptional 0 q 2 → check 0 q 2=true := by
  decide +kernel

private theorem check10 : ∀ q : Fin 12,¬exceptional 1 q 0 → check 1 q 0=true := by
  decide +kernel

private theorem check11 : ∀ q : Fin 12,¬exceptional 1 q 1 → check 1 q 1=true := by
  decide +kernel

private theorem check12 : ∀ q : Fin 12,¬exceptional 1 q 2 → check 1 q 2=true := by
  decide +kernel

private theorem check20 : ∀ q : Fin 12,¬exceptional 2 q 0 → check 2 q 0=true := by
  decide +kernel

private theorem check21 : ∀ q : Fin 12,¬exceptional 2 q 1 → check 2 q 1=true := by
  decide +kernel

private theorem check22 : ∀ q : Fin 12,¬exceptional 2 q 2 → check 2 q 2=true := by
  decide +kernel

private theorem checked (a : Fin 3) (q : Fin 12) (mode : Fin 3) :
    ¬exceptional a q mode → check a q mode=true := by
  fin_cases a <;> fin_cases mode
  · exact check00 q
  · exact check01 q
  · exact check02 q
  · exact check10 q
  · exact check11 q
  · exact check12 q
  · exact check20 q
  · exact check21 q
  · exact check22 q

theorem fits (a : Fin 3) (q : Fin 12) (mode : Fin 3) (regular : ¬exceptional a q mode)
    (i : Fin 23) (h : allowed a q mode i) : index a q mode i < quota mode := by
  obtain ⟨top,left,right⟩ := h
  have hLane : inLane a q mode i.val=true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true left,decide_eq_true right⟩
  have all := (Bool.and_eq_true_iff.mp (checked a q mode regular)).1
  have pass := List.all_eq_true.mp all i.val (List.mem_range.mpr (by omega))
  rw [hLane] at pass
  exact of_decide_eq_true pass

theorem collision (a : Fin 3) (q : Fin 12) (mode : Fin 3) (regular : ¬exceptional a q mode)
    (i j : Fin 23) (next : i.val < j.val) (hi : allowed a q mode i) (hj : allowed a q mode j)
    (same : index a q mode i=index a q mode j) : 3 ≤ j.val-i.val ∧ j.val-i.val ≤ q.val+13-threshold a := by
  let xs := line a q mode
  let c := index a q mode i
  have cFit : c < quota mode := fits a q mode regular i hi
  have cRange : c∈List.range (quota mode) := List.mem_range.mpr cFit
  have cover (w : Fin 23) (eq : index a q mode w=c) :
      w.val∈(List.range xs.size).filter (fun s=>xs[s]?.getD 9 == c) := by
    have iw : xs[w.val]?.getD 9=c := eq
    have wFit : w.val < xs.size := by
      by_contra! beyond
      rw [Array.getElem?_eq_none (by omega),Option.getD_none] at iw
      have k := mode.isLt
      unfold quota at cFit
      omega
    exact List.mem_filter.mpr ⟨List.mem_range.mpr wFit,by rw [iw,beq_self_eq_true]⟩
  have all := (Bool.and_eq_true_iff.mp (checked a q mode regular)).2
  have mem : (List.range xs.size).filter (fun s=>xs[s]?.getD 9 == c)∈groups xs (quota mode) :=
    List.mem_map.mpr ⟨c,cRange,rfl⟩
  have group := List.all_eq_true.mp all _ mem
  have up := List.all_eq_true.mp group i.val (cover i rfl)
  exact (of_decide_eq_true (List.all_eq_true.mp up j.val (cover j same.symm))) next

#print axioms fits
#print axioms collision
end Erdos556External.C13SmallCliqueRowPalettes
