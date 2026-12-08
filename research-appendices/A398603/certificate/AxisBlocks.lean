import AxisData

namespace AxisCertificate

def checkBlock (b : Nat) : Bool := (List.range 64).all fun i =>
  let t := 64*b+i
  5774 < t || checked t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allBlocks : (b : Nat) → b < 91 → checkBlock b = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | 40, _ => by decide +kernel
  | 41, _ => by decide +kernel
  | 42, _ => by decide +kernel
  | 43, _ => by decide +kernel
  | 44, _ => by decide +kernel
  | 45, _ => by decide +kernel
  | 46, _ => by decide +kernel
  | 47, _ => by decide +kernel
  | 48, _ => by decide +kernel
  | 49, _ => by decide +kernel
  | 50, _ => by decide +kernel
  | 51, _ => by decide +kernel
  | 52, _ => by decide +kernel
  | 53, _ => by decide +kernel
  | 54, _ => by decide +kernel
  | 55, _ => by decide +kernel
  | 56, _ => by decide +kernel
  | 57, _ => by decide +kernel
  | 58, _ => by decide +kernel
  | 59, _ => by decide +kernel
  | 60, _ => by decide +kernel
  | 61, _ => by decide +kernel
  | 62, _ => by decide +kernel
  | 63, _ => by decide +kernel
  | 64, _ => by decide +kernel
  | 65, _ => by decide +kernel
  | 66, _ => by decide +kernel
  | 67, _ => by decide +kernel
  | 68, _ => by decide +kernel
  | 69, _ => by decide +kernel
  | 70, _ => by decide +kernel
  | 71, _ => by decide +kernel
  | 72, _ => by decide +kernel
  | 73, _ => by decide +kernel
  | 74, _ => by decide +kernel
  | 75, _ => by decide +kernel
  | 76, _ => by decide +kernel
  | 77, _ => by decide +kernel
  | 78, _ => by decide +kernel
  | 79, _ => by decide +kernel
  | 80, _ => by decide +kernel
  | 81, _ => by decide +kernel
  | 82, _ => by decide +kernel
  | 83, _ => by decide +kernel
  | 84, _ => by decide +kernel
  | 85, _ => by decide +kernel
  | 86, _ => by decide +kernel
  | 87, _ => by decide +kernel
  | 88, _ => by decide +kernel
  | 89, _ => by decide +kernel
  | 90, _ => by decide +kernel
  | n+91, h => by omega

end AxisCertificate
