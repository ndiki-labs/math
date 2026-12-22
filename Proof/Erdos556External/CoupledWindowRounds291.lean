module
import all Erdos556External.CoupledFirstWindow291
import all Erdos556External.CoupledVariableWindows291

/-! Private R70, Christian Hissibini. r85 coupled-order transfer: preserve
both actual dimensions through the initial ordinary red passage, four green
passages and three weighted red passages. B and U need not be disjoint.
The componentwise maximum selects an entire actual family on each side.
These are necessary consumers of certified guards, not a Ramsey closure.
-/
namespace Erdos556External.CoupledWindowRounds291
open Erdos556 FanPathReturns CoupledFirstWindow291
open CoupledRecruitmentProfiles291 (g)
set_option autoImplicit false
set_option maxRecDepth 16384

structure Context {N : Nat} (m p : Nat) (colour : EdgeColouring N)
    (wanted other : Fin 3) (W : Fin (g m p) → Fin N)
    (supports : Bool → List (Fin N)) where
  lowerM : 12≤m
  cap : g m p≤m
  symmetric : ∀ x y,colour x y=colour y x
  cycleFree : ¬MonochromaticCycle (2*m+1) colour
  distinct : (supports false++supports true).Nodup
  lower : ∀ side,CoupledReturnProfiles291.sideOrder m p side≤(supports side).length
  wi : Function.Injective W
  outside : ∀ side,∀ x∈supports side,∀ j,x≠W j
  insidePalette : ∀ side,∀ x∈supports side,∀ y∈supports side,x≠y → colour x y=wanted ∨ colour x y=other
  cutPalette : ∀ side,∀ x∈supports side,∀ j,colour x (W j)=wanted ∨ colour x (W j)=other

def Context.swap {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) : Context m p colour other wanted W supports :=
  { C with
    insidePalette:=fun s x hx y hy ne=>(C.insidePalette s x hx y hy ne).symm
    cutPalette:=fun s x hx j=>(C.cutPalette s x hx j).symm }

theorem ordinary {N m p h omissions : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)} {b : Bool → Nat}
    (C : Context m p colour wanted other W supports)
    (guard : CoupledReturnProfiles291.CallGuard m p b omissions) (omitted : omissions=2*h)
    (family : Family colour wanted W supports b h) :
    Nonempty (Family colour other W supports (CoupledReturnProfiles291.derive m p b omissions) (h+1)) := by
  classical
  let w:=CoupledReturnProfiles291.order m p b omissions
  let D:=CoupledReturnProfiles291.callGap m p b omissions
  let t:=w-2
  have wLower : 6≤w:=guard.1
  have wUpper : w+omissions≤g m p := by
    have a : w≤g m p-omissions:=Nat.min_le_left _ _
    omega
  have wRoom : w≤b false+b true+1:=Nat.min_le_right _ _
  have count : t+2=w:=by dsimp [t];omega
  have reserveCount : t+1=w-1:=by dsimp [t];omega
  have length : D+2*(t+2)=2*m+1 := by
    dsimp [D,CoupledReturnProfiles291.callGap]
    rw [count]
    have :=C.cap
    omega
  have witnessRoom : t+2+2*h≤g m p := by rw [count,←omitted];exact wUpper
  have late:=guard.2
  obtain ⟨anchors,injective,_,inside,_,defects⟩:=CoupledVariableWindows291.recruit_fan_class
    b (CoupledReturnProfiles291.sideOrder m p) (CoupledReturnProfiles291.callOrder m p b omissions) (by have :=C.lowerM;omega)
    (fun s=>by
      have bound : m+2≤CoupledReturnProfiles291.callOrder m p b omissions s:=(late s).1
      have :=C.lowerM
      omega)
    (fun s=>(late s).1) (fun s=>(late s).2.1)
    (fun s=>by simpa only [CoupledReturnProfiles291.callInput,CoupledReturnProfiles291.callOrder,reserveCount] using (late s).2.2.1)
    (fun s=>(late s).2.2.2.1) (fun s=>(late s).2.2.2.2)
    (by rw [reserveCount];omega) witnessRoom length
    colour C.symmetric wanted other C.cycleFree supports C.distinct C.lower W C.wi C.outside
    C.insidePalette C.cutPalette family.labels family.injective family.inside family.defects
  exact ⟨{labels:=anchors,injective:=injective,inside:=inside,defects:=defects}⟩

theorem weighted {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)} {b0 b : Bool → Nat}
    (C : Context m p colour wanted other W supports)
    (guard : CoupledReturnProfiles291.CallGuard m p b 2) (four : ∀ side,4≤b0 side)
    (base : Family colour wanted W supports b0 1)
    (family : Family colour wanted W supports b 3) :
    Nonempty (Family colour other W supports (CoupledReturnProfiles291.derive m p b 2) 2) := by
  classical
  let w:=CoupledReturnProfiles291.order m p b 2
  let D:=CoupledReturnProfiles291.callGap m p b 2
  let n:=w-6
  have wLower : 6≤w:=guard.1
  have wUpper : w+2≤g m p := by
    have a : w≤g m p-2:=Nat.min_le_left _ _
    omega
  have wRoom : w≤b false+b true+1:=Nat.min_le_right _ _
  have count : n+6=w:=by dsimp [n];omega
  have reserveCount : n+5=w-1:=by dsimp [n];omega
  have length : D+2*(n+6)=2*m+1 := by
    dsimp [D,CoupledReturnProfiles291.callGap]
    rw [count]
    have :=C.cap
    omega
  have witnessRoom : n+8≤g m p:=by omega
  have late:=guard.2
  obtain ⟨anchors,injective,_,inside,_,defects⟩:=CoupledVariableWindows291.recruit_weighted_fan_class
    b0 b (CoupledReturnProfiles291.sideOrder m p) (CoupledReturnProfiles291.callOrder m p b 2) (by have :=C.lowerM;omega)
    (fun s=>by
      have bound : m+2≤CoupledReturnProfiles291.callOrder m p b 2 s:=(late s).1
      have :=C.lowerM
      omega)
    (fun s=>(late s).1) (fun s=>(late s).2.1)
    (fun s=>by simpa only [CoupledReturnProfiles291.callInput,CoupledReturnProfiles291.callOrder,reserveCount] using (late s).2.2.1)
    (fun s=>(late s).2.2.2.1) (fun s=>(late s).2.2.2.2)
    (by rw [reserveCount];omega) four witnessRoom length
    colour C.symmetric wanted other C.cycleFree supports C.distinct C.lower W C.wi C.outside
    C.insidePalette C.cutPalette base.labels family.labels base.injective family.injective
    base.inside family.inside base.defects family.defects
  exact ⟨{labels:=anchors,injective:=injective,inside:=inside,defects:=defects}⟩

theorem select_max {N k h : Nat} {colour : EdgeColouring N} {c : Fin 3}
    {W : Fin k → Fin N} {supports : Bool → List (Fin N)} {a b : Bool → Nat}
    (left : Family colour c W supports a h) (right : Family colour c W supports b h) :
    Nonempty (Family colour c W supports (fun side=>max (a side) (b side)) h) := by
  classical
  have each : ∀ side,∃ labels : Fin (max (a side) (b side)) → Fin N,
      Function.Injective labels ∧ (∀ i,labels i∈supports side) ∧
      ∀ i,(missing colour c W (labels i)).length≤h := by
    intro side
    by_cases smaller : a side≤b side
    · rw [Nat.max_eq_right smaller]
      exact ⟨right.labels side,right.injective side,right.inside side,right.defects side⟩
    · rw [Nat.max_eq_left (by omega)]
      exact ⟨left.labels side,left.injective side,left.inside side,left.defects side⟩
  let labels:=fun side=>Classical.choose (each side)
  have spec:=fun side=>Classical.choose_spec (each side)
  exact ⟨{
    labels:=labels
    injective:=fun s=>(spec s).1
    inside:=fun s=>(spec s).2.1
    defects:=fun s=>(spec s).2.2}⟩

structure StageFamilies {N m p : Nat} (colour : EdgeColouring N) (wanted other : Fin 3)
    (W : Fin (g m p) → Fin N) (supports : Bool → List (Fin N)) (i : Nat) where
  red : Family colour wanted W supports (CoupledReturnProfiles291.stage m p i).1 2
  green : Family colour other W supports (CoupledReturnProfiles291.stage m p i).2 3

theorem four_rounds {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) (guards : CoupledReturnProfiles291.Guard m p)
    (base : Family colour other W supports (CoupledReturnProfiles291.initial m p) 1) :
    Nonempty (StageFamilies colour wanted other W supports 3) := by
  classical
  have four : ∀ side,4≤CoupledReturnProfiles291.initial m p side:=fun side=>(guards.2.1 side).2.2.2.2.2.2
  have baseRed:=ordinary C.swap guards.2.2.1.1 rfl base
  obtain ⟨red⟩:=baseRed
  obtain ⟨green⟩:=ordinary C (guards.2.2.1.2.1 ⟨0,by decide⟩) rfl red
  have start : Nonempty (StageFamilies colour wanted other W supports 0):=⟨{red:=red,green:=green}⟩
  have next : ∀ i,i<3 → StageFamilies colour wanted other W supports i →
      Nonempty (StageFamilies colour wanted other W supports (i+1)) := by
    intro i hi old
    obtain ⟨newRed⟩:=weighted C.swap (guards.2.2.1.2.2 ⟨i,hi⟩) four base old.green
    obtain ⟨red⟩:=select_max old.red newRed
    obtain ⟨newGreen⟩:=ordinary C (guards.2.2.1.2.1 ⟨i+1,by omega⟩) rfl red
    obtain ⟨green⟩:=select_max old.green newGreen
    exact ⟨{red:=red,green:=green}⟩
  obtain ⟨s0⟩:=start
  obtain ⟨s1⟩:=next 0 (by decide) s0
  obtain ⟨s2⟩:=next 1 (by decide) s1
  exact next 2 (by decide) s2

#print axioms ordinary
#print axioms weighted
#print axioms select_max
#print axioms four_rounds
end Erdos556External.CoupledWindowRounds291
