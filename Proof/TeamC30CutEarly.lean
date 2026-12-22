module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutEarly
open TeamC30CutRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem part0 : ∀ i : Fin 10, row (0+i.val)=true := by decide +kernel
private theorem part10 : ∀ i : Fin 10, row (10+i.val)=true := by decide +kernel
private theorem part20 : ∀ i : Fin 10, row (20+i.val)=true := by decide +kernel
private theorem part30 : ∀ i : Fin 10, row (30+i.val)=true := by decide +kernel
private theorem part40 : ∀ i : Fin 10, row (40+i.val)=true := by decide +kernel
private theorem part50 : ∀ i : Fin 10, row (50+i.val)=true := by decide +kernel

theorem at_order (s : Nat) (small : s<60) : row s=true := by
  by_cases first0 : s<10
  · obtain h := part0 (⟨s-0,by omega⟩ : Fin 10)
    simpa only [show 0+(s-0)=s by omega] using h
  by_cases first10 : s<20
  · obtain h := part10 (⟨s-10,by omega⟩ : Fin 10)
    simpa only [show 10+(s-10)=s by omega] using h
  by_cases first20 : s<30
  · obtain h := part20 (⟨s-20,by omega⟩ : Fin 10)
    simpa only [show 20+(s-20)=s by omega] using h
  by_cases first30 : s<40
  · obtain h := part30 (⟨s-30,by omega⟩ : Fin 10)
    simpa only [show 30+(s-30)=s by omega] using h
  by_cases first40 : s<50
  · obtain h := part40 (⟨s-40,by omega⟩ : Fin 10)
    simpa only [show 40+(s-40)=s by omega] using h
  obtain h := part50 (⟨s-50,by omega⟩ : Fin 10)
  simpa only [show 50+(s-50)=s by omega] using h

#print axioms at_order
end Erdos556External.TeamC30CutEarly
