// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

// Package spec provides independent reference implementations for testing the locus package.
package spec

import "math/big"

// Shape describes a ball or box. A point is a ball of radius zero.
type Shape struct {
	Dim    int
	Box    bool
	A, B   [3]int32
	Radius int32
}

// Intersects tests closed shapes using arbitrary-precision arithmetic.
// It returns false unless both shapes are 2D or both are 3D.
func Intersects(a, b Shape) bool {
	if a.Dim != b.Dim || a.Dim < 2 || a.Dim > 3 {
		return false
	}
	if a.Box && b.Box {
		for i := range a.Dim {
			if a.A[i] > b.B[i] || b.A[i] > a.B[i] {
				return false
			}
		}
		return true
	}
	distance := new(big.Int)
	for i := range a.Dim {
		x, y := int64(a.A[i]), int64(b.A[i])
		if a.Box {
			if y < x {
				x = int64(a.A[i])
			} else if y > int64(a.B[i]) {
				x = int64(a.B[i])
			} else {
				x = y
			}
		} else if b.Box {
			if x < y {
				y = int64(b.A[i])
			} else if x > int64(b.B[i]) {
				y = int64(b.B[i])
			} else {
				y = x
			}
		}
		delta := new(big.Int).Sub(big.NewInt(x), big.NewInt(y))
		distance.Add(distance, new(big.Int).Mul(delta, delta))
	}
	radius := int64(0)
	if !a.Box {
		radius += int64(a.Radius)
	}
	if !b.Box {
		radius += int64(b.Radius)
	}
	r := big.NewInt(radius)
	return distance.Cmp(new(big.Int).Mul(r, r)) <= 0
}
