// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

// Package locus provides lock-free spatial indexing and region events.
//
// Spaces contain exact, fixed-point geometry in two or three dimensions.
// A snapshot lets callers search one version while the space changes.
// A subscription lists the entities that intersect its region when it starts,
// then reports which entities enter or leave. After the initial list,
// [Batch.Through] gives the last version the subscription has finished checking.
// Callers supply the output buffers, advance their cursors and release their handles.
package locus
