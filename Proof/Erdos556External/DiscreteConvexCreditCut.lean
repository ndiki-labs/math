module
public meta import Lean.PrivateName
import all Erdos556External.DiscreteConvexThreeCut
import Lean

/-! Christian Hissibini, private. Endpoint reduction for the
three-part separator budget with two saved credits. On each chosen
convex piece the credit is constant. Physical permutation of the
three target sizes therefore preserves the two largest credits. -/
namespace Erdos556External.DiscreteConvexCreditCut

open DiscreteConvexCutEnds
set_option autoImplicit false

macro "pushPairFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.DiscreteConvexThreeCut name.getId))

def bestTwo (x y z : Nat) : Nat :=
  max (x+y) (max (x+z) (y+z))

private theorem swap_first (x y z : Nat) : bestTwo y x z=bestTwo x y z := by
  unfold bestTwo
  rw [Nat.add_comm y x,Nat.max_comm (y+z) (x+z)]

private theorem swap_last (x y z : Nat) : bestTwo x z y=bestTwo x y z := by
  unfold bestTwo
  rw [Nat.add_comm z y]
  omega

theorem of_two_endpoints {f κ : Nat → Nat} {anchors : Nat → Prop}
    {lo hi total bound : Nat}
    (pieces : ∀ x,lo≤x → x≤hi → ∃ l r,lo≤l ∧ l≤x ∧ x≤r ∧ r≤hi ∧ anchors l ∧ anchors r ∧
      Convex f l r ∧ ∀ w,l≤w → w≤r → κ w=κ x)
    (checked : ∀ a b c,lo≤a → a≤hi → lo≤b → b≤hi → lo≤c → c≤hi →
      a+b+c=total → anchors a → anchors b →
        f a+f b+f c≤bound+bestTwo (κ a) (κ b) (κ c))
    {x y z : Nat} (xIn : lo≤x ∧ x≤hi) (yIn : lo≤y ∧ y≤hi) (zIn : lo≤z ∧ z≤hi)
    (sum : x+y+z=total) : f x+f y+f z≤bound+bestTwo (κ x) (κ y) (κ z) := by
  obtain ⟨lx,rx,loX,xL,xH,hiX,inLX,inRX,cx,kx⟩ := pieces x xIn.1 xIn.2
  obtain ⟨ly,ry,loY,yL,yH,hiY,inLY,inRY,cy,ky⟩ := pieces y yIn.1 yIn.2
  obtain ⟨lz,rz,loZ,zL,zH,hiZ,inLZ,inRZ,cz,kz⟩ := pieces z zIn.1 zIn.2
  obtain ⟨a,b,al,ar,bl,br,firstMass,firstGain,firstEnd⟩ :=
    (pushPairFact% Erdos556External.DiscreteConvexThreeCut.push_pair) ⟨xL,xH⟩ ⟨yL,yH⟩ cx cy
  rcases firstEnd with aEnd | bEnd
  · have atA : anchors a := by rcases aEnd with rfl | rfl <;> assumption
    have creditA := kx a al ar
    obtain ⟨v,w,vl,vr,wl,wr,mass,gain,endpoint⟩ :=
      (pushPairFact% Erdos556External.DiscreteConvexThreeCut.push_pair) ⟨bl,br⟩ ⟨zL,zH⟩ cy cz
    have creditV := ky v vl vr
    have creditW := kz w wl wr
    rcases endpoint with vEnd | wEnd
    · have atV : anchors v := by rcases vEnd with rfl | rfl <;> assumption
      have pass := checked a v w (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) atA atV
      rw [creditA,creditV,creditW] at pass
      omega
    have atW : anchors w := by rcases wEnd with rfl | rfl <;> assumption
    have pass := checked a w v (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) atA atW
    rw [creditA,creditV,creditW,swap_last] at pass
    omega
  have atB : anchors b := by rcases bEnd with rfl | rfl <;> assumption
  have creditB := ky b bl br
  obtain ⟨v,w,vl,vr,wl,wr,mass,gain,endpoint⟩ :=
    (pushPairFact% Erdos556External.DiscreteConvexThreeCut.push_pair) ⟨al,ar⟩ ⟨zL,zH⟩ cx cz
  have creditV := kx v vl vr
  have creditW := kz w wl wr
  rcases endpoint with vEnd | wEnd
  · have atV : anchors v := by rcases vEnd with rfl | rfl <;> assumption
    have pass := checked b v w (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) atB atV
    rw [creditB,creditV,creditW,swap_first] at pass
    omega
  have atW : anchors w := by rcases wEnd with rfl | rfl <;> assumption
  have pass := checked b w v (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) atB atW
  rw [creditB,creditV,creditW,swap_last,swap_first] at pass
  omega

#print axioms of_two_endpoints

end Erdos556External.DiscreteConvexCreditCut
