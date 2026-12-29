prelude
import HarmonicBounds
import HarmonicCertificates

/- Independent client statements. The estimates below use natural
   numerators after multiplication by positive denominators. -/
namespace ReadExample

theorem mixture (a b z u v : Nat) (ha : 0 < a+b) (hu : u < z) (hv : v < z) :
    a*u + b*v < (a+b)*z :=
  HarmonicBounds.dctBlend a b z u v hu hv ha

theorem normBound (d : Nat) :
    8*(d*d)+(48*d+72) = 8*(d+2)*(d+4)+8 :=
  (HarmonicBounds.fourthGap d).symm

theorem exampleThreshold :
    (HarmonicBounds.disc 10 12).1 = (HarmonicBounds.disc 10 12).2 + 47688 :=
  HarmonicBounds.finiteDisc.2.2.2.2.2.2.2

theorem smallGap : HarmonicCertificates.line 3 2 5 1 8 325763 :=
  HarmonicCertificates.gapLeft3

#print axioms mixture
#print axioms normBound
#print axioms exampleThreshold
#print axioms smallGap
end ReadExample
