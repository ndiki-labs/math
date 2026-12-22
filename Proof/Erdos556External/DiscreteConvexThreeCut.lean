module
import all Erdos556External.DiscreteConvexCutEnds

/-! Christian Hissibini, private. A three-part budget with fixed total
and piecewise convex caps is bounded by a choice with at least two
parts at endpoints of their pieces. -/
namespace Erdos556External.DiscreteConvexThreeCut

open DiscreteConvexCutEnds
set_option autoImplicit false

private theorem push_pair {f : Nat → Nat} {x y lX rX lY rY : Nat}
    (xIn : lX≤x ∧ x≤rX) (yIn : lY≤y ∧ y≤rY)
    (cx : Convex f lX rX) (cy : Convex f lY rY) :
    ∃ a b,lX≤a ∧ a≤rX ∧ lY≤b ∧ b≤rY ∧ a+b=x+y ∧ f x+f y≤f a+f b ∧
      ((a=lX ∨ a=rX) ∨ (b=lY ∨ b=rY)) := by
  let n := x+y
  let lo := max lX (n-rY)
  let hi := min rX (n-lY)
  have lIn : lX≤lo ∧ lo≤x := by
    refine ⟨Nat.le_max_left _ _,Nat.max_le.mpr ⟨xIn.1,?_⟩⟩
    dsimp only [n]
    omega
  have hIn : x≤hi ∧ hi≤rX := by
    refine ⟨Nat.le_min.mpr ⟨xIn.2,?_⟩,Nat.min_le_left _ _⟩
    dsimp only [n]
    omega
  have acrossL : n-lo≤rY := by
    have h : n-rY≤lo := Nat.le_max_right _ _
    omega
  have acrossH : lY≤n-hi := by
    have h : hi≤n-lY := Nat.min_le_right _ _
    omega
  have room : hi≤n := by omega
  have xConv : Convex f (lo+0) (hi+0) := by
    intro i low high
    exact cx i (by omega) (by omega)
  have yConv : Convex f (n-hi) (n-lo) := by
    intro i low high
    exact cy i (by omega) (by omega)
  let service (i : Nat) := f (i+0)+f (n-i)
  have convex : Convex service lo hi := glued room xConv yConv
  have top := of_endcaps convex lIn.2 hIn.1
    (Nat.le_max_left (service lo) (service hi)) (Nat.le_max_right (service lo) (service hi))
  have settled (z : Nat) (inside : lo≤z ∧ z≤hi) (cap : service x≤service z)
      (endcap : z=lo ∨ z=hi) :
      ∃ a b,lX≤a ∧ a≤rX ∧ lY≤b ∧ b≤rY ∧ a+b=x+y ∧ f x+f y≤f a+f b ∧
        ((a=lX ∨ a=rX) ∨ (b=lY ∨ b=rY)) := by
    have shape : y=n-x := by dsimp only [n];omega
    change f x+f (n-x)≤f z+f (n-z) at cap
    rw [←shape] at cap
    refine ⟨z,n-z,by omega,by omega,by omega,by omega,by omega,cap,?_⟩
    rcases endcap with rfl | rfl
    · by_cases before : n-rY≤lX
      · exact Or.inl (Or.inl (Nat.max_eq_left before))
      exact Or.inr (Or.inr (by
        dsimp only [lo]
        rw [Nat.max_eq_right (by omega : lX≤n-rY)]
        omega))
    by_cases after : rX≤n-lY
    · exact Or.inl (Or.inr (Nat.min_eq_left after))
    exact Or.inr (Or.inl (by
      dsimp only [hi]
      rw [Nat.min_eq_right (by omega : n-lY≤rX)]
      omega))
  by_cases order : service hi≤service lo
  · rw [Nat.max_eq_left order] at top
    exact settled lo ⟨Nat.le_refl _,by omega⟩ top (Or.inl rfl)
  rw [Nat.max_eq_right (by omega : service lo≤service hi)] at top
  exact settled hi ⟨by omega,Nat.le_refl _⟩ top (Or.inr rfl)

theorem of_two_endpoints {f : Nat → Nat} {anchors : Nat → Prop}
    {lo hi total bound : Nat}
    (pieces : ∀ x,lo≤x → x≤hi → ∃ l r,lo≤l ∧ l≤x ∧ x≤r ∧ r≤hi ∧
      anchors l ∧ anchors r ∧ Convex f l r)
    (checked : ∀ a b c,lo≤a → a≤hi → lo≤b → b≤hi → lo≤c → c≤hi →
      a+b+c=total → anchors a → anchors b → f a+f b+f c≤bound)
    {x y z : Nat} (xIn : lo≤x ∧ x≤hi) (yIn : lo≤y ∧ y≤hi) (zIn : lo≤z ∧ z≤hi)
    (sum : x+y+z=total) : f x+f y+f z≤bound := by
  obtain ⟨lx,rx,loX,xL,xH,hiX,inLX,inRX,cx⟩ := pieces x xIn.1 xIn.2
  obtain ⟨ly,ry,loY,yL,yH,hiY,inLY,inRY,cy⟩ := pieces y yIn.1 yIn.2
  obtain ⟨lz,rz,loZ,zL,zH,hiZ,inLZ,inRZ,cz⟩ := pieces z zIn.1 zIn.2
  obtain ⟨a,b,al,ar,bl,br,firstMass,firstGain,firstEnd⟩ := push_pair ⟨xL,xH⟩ ⟨yL,yH⟩ cx cy
  rcases firstEnd with aEnd | bEnd
  · have atA : anchors a := by rcases aEnd with rfl | rfl <;> assumption
    obtain ⟨v,w,vl,vr,wl,wr,mass,gain,endpoint⟩ := push_pair ⟨bl,br⟩ ⟨zL,zH⟩ cy cz
    rcases endpoint with vEnd | wEnd
    · have atV : anchors v := by rcases vEnd with rfl | rfl <;> assumption
      have pass := checked a v w (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) atA atV
      omega
    have atW : anchors w := by rcases wEnd with rfl | rfl <;> assumption
    have pass := checked a w v (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) atA atW
    omega
  have atB : anchors b := by rcases bEnd with rfl | rfl <;> assumption
  obtain ⟨v,w,vl,vr,wl,wr,mass,gain,endpoint⟩ := push_pair ⟨al,ar⟩ ⟨zL,zH⟩ cx cz
  rcases endpoint with vEnd | wEnd
  · have atV : anchors v := by rcases vEnd with rfl | rfl <;> assumption
    have pass := checked b v w (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) atB atV
    omega
  have atW : anchors w := by rcases wEnd with rfl | rfl <;> assumption
  have pass := checked b w v (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) atB atW
  omega

#print axioms of_two_endpoints

end Erdos556External.DiscreteConvexThreeCut
