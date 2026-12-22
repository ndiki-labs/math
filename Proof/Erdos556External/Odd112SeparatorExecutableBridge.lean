module
import all Erdos556External.Odd112SeparatorExecutable
import all Erdos556External.Odd112TwoCutCertificate
import all Erdos556External.Odd112TripleCertificate

/-! Christian Hissibini, private candidate. Relate exactly the
computed separator rows to the two Boolean premises of the graph root.
Requires the selected revision with the constant lower offset 14. -/
namespace Erdos556External.Odd112SeparatorExecutableBridge

set_option autoImplicit false

private theorem choose_matches (t : Nat) :
    AdaptiveTwoCutExecutable.chooseTwo t=Nat.choose t 2 := by
  unfold AdaptiveTwoCutExecutable.chooseTwo
  have degree := InitialHereditaryCore.choose_twice t
  omega

private theorem cap_check_eq (m s t lo hi saved : Nat) :
    Odd112SeparatorExecutable.capCheck m s t lo hi saved=
      Odd112TwoCutCertificate.capCheck m s t lo hi saved := rfl

private theorem credited_eq (m s t lo hi : Nat) :
    Odd112SeparatorExecutable.credited m s t lo hi=Odd112TwoCutCertificate.credited m s t lo hi := by
  simp only [Odd112SeparatorExecutable.credited,Odd112TwoCutCertificate.credited,cap_check_eq,choose_matches]

private theorem interval_eq (m s t lo hi : Nat) :
    Odd112SeparatorExecutable.interval m s t lo hi=Odd112TwoCutCertificate.interval m s t lo hi := by
  simp only [Odd112SeparatorExecutable.interval,Odd112TwoCutCertificate.interval,credited_eq]

private theorem two_eq (m s t : Nat) :
    Odd112SeparatorExecutable.two m s t=Odd112TwoCutCertificate.row m s t := by
  simp only [Odd112SeparatorExecutable.two,Odd112TwoCutCertificate.row,Odd112SeparatorExecutable.offset,
    OddAdaptiveTwoCutFrontier.degreeAfter,AdaptiveTwoCutChecker.lowEnd,interval_eq]

theorem check_two_eq (m : Nat) :
    Odd112SeparatorExecutable.checkTwo m=Odd112TwoCutCertificate.verify m := by
  simp only [Odd112SeparatorExecutable.checkTwo,Odd112TwoCutCertificate.verify,two_eq]

private theorem anchors_eq (m s : Nat) :
    Odd112SeparatorExecutable.anchors m s=Odd112TripleCertificate.anchors m s := rfl

private theorem credit_eq (m t r : Nat) :
    Odd112SeparatorExecutable.credit m t r=Odd112CreditFormula.formula m t r := by
  simp only [Odd112SeparatorExecutable.credit,Odd112CreditFormula.formula,choose_matches]

private theorem three_point_eq (m s t x y : Nat) :
    Odd112SeparatorExecutable.threePoint m s t x y=Odd112TripleCertificate.check m s t x y := by
  simp only [Odd112SeparatorExecutable.threePoint,Odd112TripleCertificate.check,
    Odd112SeparatorExecutable.offset,DiscreteConvexCreditCut.bestTwo,credit_eq]
  split <;> simp_all

theorem check_three_eq (m : Nat) :
    Odd112SeparatorExecutable.checkThree m=Odd112TripleCertificate.verify m := by
  simp only [Odd112SeparatorExecutable.checkThree,Odd112TripleCertificate.verify,
    Odd112SeparatorExecutable.three,anchors_eq,three_point_eq]

end Erdos556External.Odd112SeparatorExecutableBridge
