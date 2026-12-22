module
import all C7CorePaths
namespace Erdos556External.C7CoreTransfer
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths
open C7TriangleGap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {n m : Nat} {G : Graph n} {A B : Finset (Fin n)}

structure Clean (G : Graph n) (A B : Finset (Fin n)) : Prop where
  apart : Disjoint A B
  left : ∀ x∈A,∀ y∈A,¬G.Adj x y
  right : ∀ x∈B,∀ y∈B,¬G.Adj x y
  meet : ∀ x∈A,∀ y∈A,∃ b,b∈B ∧ G.Adj x b ∧ G.Adj y b
  three : A.card+B.card≤21→∀ x∈A,∀ y∈B,∃ b a,b∈B ∧ a∈A ∧ b≠y ∧ a≠x ∧ G.Adj x b ∧ G.Adj b a ∧ G.Adj a y
  four : ∀ x∈A,∀ y∈A,∀ w,Long G A B x y w
  five : ∀ x∈A,∀ y∈B,∃ b c a d,b∈B ∧ c∈B ∧ a∈A ∧ d∈A ∧ b≠c ∧ b≠y ∧ c≠y ∧
    a≠x ∧ d≠x ∧ a≠d ∧ G.Adj x b ∧ G.Adj b a ∧ G.Adj c a ∧ G.Adj d c ∧ G.Adj d y

theorem profiled (f : Fin m ↪ Fin n) {U V : Finset (Fin m)} (s : Shore (G.induced f) U V)
    (smallU : U.card≤11) (smallV : V.card≤11) : Clean G (U.map f) (V.map f) := by
  let H := G.induced f
  have avoid (tiny : U.card+V.card≤21) (x : Fin m) (hx : x∈U) (y : Fin m) (hy : y∈V) :
      ∃ b a,b∈V ∧ a∈U ∧ b≠y ∧ a≠x ∧ H.Adj x b ∧ H.Adj b a ∧ H.Adj a y := by
    have many := enough s hx
    by_contra! no
    have one (b : Fin m) (hb : b∈contacts H V x) (byy : b≠y) :
        contacts H U b ∩ contacts H U y ⊆ {x} := by
      intro a ha
      obtain ⟨l,r⟩ := Finset.mem_inter.mp ha
      obtain ⟨aa,ba⟩ := member.mp l
      have ay := H.symmetric (member.mp r).2
      obtain ⟨bb,xb⟩ := member.mp hb
      by_contra e
      exact no b a bb aa byy (fun h=>e (Finset.mem_singleton.mpr h)) xb ba ay
    obtain ⟨b,hb,nb⟩ := fresh (U:=contacts H V x) (D:={y}) (by
      rw [Finset.card_singleton];change 3≤(contacts H V x).card at many;omega)
    have byy : b≠y := fun e=>nb (Finset.mem_singleton.mpr e)
    have lim := Finset.card_le_card (one b hb byy)
    rw [Finset.card_singleton] at lim
    by_cases twelve : m=12
    · have plenty := small_common (C7CoreSides.flip s) twelve (member.mp hb).1 hy
      exact (Nat.not_le.mpr (by decide : 1<3)) (plenty.trans lim)
    have gt : 13≤m := by have:=s.size;omega
    have d := major s gt smallU
    obtain ⟨a,aa,ba,ya⟩ := overlap (C7CoreSides.flip s) smallU (member.mp hb).1 hy
    have eq := one b hb byy (Finset.mem_inter.mpr ⟨member.mpr ⟨aa,ba⟩,member.mpr ⟨aa,ya⟩⟩)
    have ea := Finset.mem_singleton.mp eq
    subst x
    obtain ⟨z,hz,nz⟩ := fresh (U:=contacts H U y) (D:={a}) (by
      rw [Finset.card_singleton]; have more : 3≤(contacts H U y).card := enough (C7CoreSides.flip s) hy;omega)
    obtain ⟨zu,yz⟩ := member.mp hz
    have za : z≠a := fun e=>nz (Finset.mem_singleton.mpr e)
    have alt : ∀ t,t∈contacts H V z→t≠y→t∉contacts H V a := by
      intro t ht diff ha
      have bad := one t ha diff (Finset.mem_inter.mpr ⟨member.mpr ⟨zu,H.symmetric (member.mp ht).2⟩,hz⟩)
      exact za (Finset.mem_singleton.mp bad)
    have common : contacts H V a ∩ contacts H V z ⊆ {y} := by
      intro t ht
      obtain ⟨l,r⟩ := Finset.mem_inter.mp ht
      by_contra miss
      exact alt t r (fun e=>miss (Finset.mem_singleton.mpr e)) l
    have price := Finset.card_le_card common
    rw [Finset.card_singleton] at price
    have pay := Finset.card_union_add_card_inter (contacts H V a) (contacts H V z)
    have bound := Finset.card_le_card (show contacts H V a ∪ contacts H V z ⊆ V from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [degree_contacts s aa,degree_contacts s zu] at pay
    have higha := s.high a
    have highz := s.high z
    have d' := major (C7CoreSides.flip s) gt smallV
    have extra : U.card+V.card=m := sizes s
    have scale : m≤4*cutoff m-3 := by
      have := s.size
      have both := sizes s
      unfold cutoff
      split_ifs <;> omega
    have pay' := Finset.card_union_add_card_inter (contacts H U b) (contacts H U y)
    have bound' := Finset.card_le_card (show contacts H U b ∪ contacts H U y ⊆ U from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [degree_contacts (C7CoreSides.flip s) (member.mp hb).1,degree_contacts (C7CoreSides.flip s) hy] at pay'
    have highb := s.high b
    have highy := s.high y
    omega

  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hz'
    exact Finset.disjoint_left.mp s.apart hi (f.injective e ▸ hj)
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact s.left _ hi _ hj
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact s.right _ hi _ hj
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨b,hb,bi,bj⟩ := overlap s smallV hi hj
    exact ⟨f b,Finset.mem_map.mpr ⟨_,hb,rfl⟩,bi,bj⟩
  · intro tiny x hx y hy
    rw [Finset.card_map,Finset.card_map] at tiny
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨b,a,hb,ha,bj,ai,ib,ba,aj⟩ := avoid tiny _ hi _ hj
    exact ⟨f b,f a,Finset.mem_map.mpr ⟨_,hb,rfl⟩,Finset.mem_map.mpr ⟨_,ha,rfl⟩,
      fun e=>bj (f.injective e),fun e=>ai (f.injective e),ib,ba,aj⟩
  · intro x hx y hy w
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    have choose : ∃ t,∀ l,f l=w→l=t := by
      by_cases some : ∃ l,f l=w
      · obtain ⟨l,rfl⟩ := some
        exact ⟨l,fun _ e=>f.injective e⟩
      exact ⟨i,fun l e=>(some ⟨l,e⟩).elim⟩
    obtain ⟨t,wt⟩ := choose
    obtain ⟨b,c,a,hb,hc,ha,bc,bt,ct,ai,aj,ib,ba,ca,jc⟩ := route s smallU hi hj t
    exact ⟨f b,f c,f a,Finset.mem_map.mpr ⟨_,hb,rfl⟩,Finset.mem_map.mpr ⟨_,hc,rfl⟩,
      Finset.mem_map.mpr ⟨_,ha,rfl⟩,fun e=>bc (f.injective e),fun e=>bt (wt _ e),
      fun e=>ct (wt _ e),fun e=>ai (f.injective e),fun e=>aj (f.injective e),ib,ba,ca,jc⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨d,hd,di⟩ := fresh (U:=contacts H U j) (D:={i}) (by
    have : 3≤(contacts H U j).card := enough (C7CoreSides.flip s) hj
    rw [Finset.card_singleton];omega)
  obtain ⟨du,jd⟩ := member.mp hd
  have neq : d≠i := fun e=>di (Finset.mem_singleton.mpr e)
  obtain ⟨b,c,a,hb,hc,ha,bc,bj,cj,ai,ad,ib,ba,ca,dc⟩ := route s smallU hi du j
  exact ⟨f b,f c,f a,f d,Finset.mem_map.mpr ⟨_,hb,rfl⟩,Finset.mem_map.mpr ⟨_,hc,rfl⟩,
    Finset.mem_map.mpr ⟨_,ha,rfl⟩,Finset.mem_map.mpr ⟨_,du,rfl⟩,
    fun e=>bc (f.injective e),fun e=>bj (f.injective e),fun e=>cj (f.injective e),
    fun e=>ai (f.injective e),fun e=>neq (f.injective e),fun e=>ad (f.injective e),
    ib,ba,ca,dc,H.symmetric jd⟩

#print axioms profiled
end Erdos556External.C7CoreTransfer
