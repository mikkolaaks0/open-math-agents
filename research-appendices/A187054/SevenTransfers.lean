import Mathlib

namespace SevenTransfers

theorem double_to_mixed (z u v : ℤ) :
    (z+2*u)^2 + (z-2*u)^2 + (4*v)^2 =
      2 * (z^2 + 4*u^2 + 8*v^2) := by ring

theorem triple_binary (u v : ℤ) :
    3 * (u^2+2*v^2) = (u-2*v)^2 + 2*(u+v)^2 := by ring

theorem remove_common_three (x y : ℤ) :
    (x+8*y)^2 + 8*(x-y)^2 = 9*(x^2 + 8*y^2) := by ring

theorem seven_binary (x z : ℤ) :
    (x+12*z)^2 + 3*(4*x-z)^2 = 49*(x^2+3*z^2) := by ring

theorem seven_zero_coordinate (x z : ℤ) :
    (-6*(x+z))^2 + (-x+6*z)^2 + 3*(-2*x+5*z)^2 =
      49*(x^2+3*z^2) := by ring

theorem seven_zero_coordinate_when_three_dvd (x z : ℤ) :
    (7*x)^2 + (12*z)^2 + 3*(-z)^2 = 49*(x^2+3*z^2) := by ring

end SevenTransfers
