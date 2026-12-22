module
import all C8StampedStaticRim

/-! Christian Hissibini, private. A chord witness is checked once, and
can then be used in every attachment profile containing its two ends. -/
namespace Erdos556External.C8CertifiedRimRecords
open RamseyC9 ExteriorBlockReduction C8AnchorChord C8AdaptiveRimCover
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

structure Witness (m : Nat) where
  record : Record m
  valid : test record.a record.b record.chord record.split record.left record.right=true

def incident {m : Nat} (out : List (Fin m)) (w : Witness m) : Bool :=
  out.contains w.record.a && out.contains w.record.b

def assemble {m : Nat} (rows : List (Row m)) (limit : Nat)
    (out : List (Fin m)) (witnesses : List (Witness m))
    (hits : witnesses.all (incident out)=true)
    (total : (edgePairs m).countP C8RimCover.rim+
      rows.countP (C8StampedStaticRim.live (stamp (witnesses.map (fun w=>w.record.chord))))≤limit) :
    C8StampedStaticRim.Cell rows limit := by
  refine ⟨out,witnesses.map Witness.record,⟨?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro r mem
    obtain ⟨w,selected,rfl⟩ := List.mem_map.mp mem
    have both := List.all_eq_true.mp hits w selected
    simp only [incident,Bool.and_eq_true] at both
    unfold recordsOK
    rw [both.1,both.2,w.valid]
    decide
  · simpa only [List.map_map,Function.comp_def] using total

#print axioms assemble
end Erdos556External.C8CertifiedRimRecords
